"""Check the v1.7.3 release, its claim inventory and the saved kernel evidence."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parents[1]
records = root / "verification"
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {"goal": 77, "source": 4, "bundle": 3, "proof": 181}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def read(file):
    return file.read_text(encoding="utf-8-sig")


def snapshot():
    manifest = json.loads(read(records / "manifest.json"))
    expected_files = manifest["file_sha256"]
    files = [p for p in root.iterdir() if p.is_file()]
    for folder in ("VLFProof", "review", "verification", ".github"):
        files.extend(p for p in (root / folder).rglob("*")
                     if p.is_file() and "__pycache__" not in p.parts and p != records / "manifest.json")
    current = {p.relative_to(root).as_posix(): sha(p) for p in files}
    changed = sorted(n for n in current.keys() | expected_files.keys() if current.get(n) != expected_files.get(n))
    require(not changed, f"Changed release files: {changed}")
    tree = hashlib.sha256()
    for name, digest in sorted(current.items()):
        if name.endswith(".lean") or name in {"lean-toolchain", "lakefile.toml", "lake-manifest.json", "verification/targets.tsv"}:
            tree.update(name.encode("utf8") + bytes([0]) + bytes.fromhex(digest))
    require(tree.hexdigest() == manifest["project_source_tree_sha256"], "Source tree digest mismatch")
    print(f"Matched {len(current)} release files by SHA-256.")


def inventory():
    with (records / "targets.tsv").open(encoding="utf8", newline="") as f:
        targets = list(csv.DictReader(f, delimiter="\t"))
    require(Counter(t["kind"] for t in targets) == expected, "Claim inventory changed")
    require(len(set(t["declaration"] for t in targets)) == len(targets), "Duplicate claim")
    listing = read(records / "statements.txt")
    for t in targets:
        name = t["declaration"]
        require((root / t["file"]).is_file(), f"Missing module for {name}")
        pattern = (r"^@?" if t["kind"] == "proof" else r"^def ") + re.escape(name) + r"\s*:"
        require(len(re.findall(pattern, listing, re.M)) == 1, f"Missing or repeated signature: {name}")
    require(len(re.findall(r"^#check ", read(root / "Verify.lean"), re.M)) == expected["goal"],
            "Number of goal checks changed")
    modules = [root / "VLFProof.lean", *sorted((root / "VLFProof").rglob("*.lean"))]
    for file in modules:
        code = re.sub(r"/-.*?-/|--[^\n]*", "", read(file), flags=re.S)
        forbidden = re.search(r"\b(sorry|admit|sorryAx|axiom|opaque|unsafe|partial|native_decide|"
                              r"implemented_by|extern|run_cmd|elab|set_option)\b", code)
        require(not forbidden, f"Check {file.name}: {forbidden}")
    print(f"Matched all {len(targets)} signatures. Checked {len(modules)} proof files for bypasses.")
    return {p.relative_to(root).with_suffix("").as_posix().replace("/", ".") for p in modules}


def evidence(modules):
    replay = read(records / "current-replay.log")
    external = read(records / "external.log")
    results = read(records / "result-audit.log")
    alignment = read(records / "alignment.log")
    for log in [replay, external, results, alignment, read(records / "statements.txt")]:
        require("warning:" not in log.lower() and "⚠" not in log, "Unexpected warning in a success log")
        require("error:" not in log and "sorryAx" not in log and "declaration uses 'sorry'" not in log,
                "Errors or proof placeholders in a success log")
    built = re.findall(r"\] Built (VLFProof(?:\.\w+)*) \(", replay)
    checked = re.findall(r"^checked-module (\S+) stored=\d+ excluded=0 ", replay, re.M)
    require(set(built) == modules and len(built) == len(modules), "Missing clean build record")
    require(set(checked) == modules and len(checked) == len(modules), "Incomplete replay")
    audit = re.search(r"Audited (\d+) local declarations, (\d+) source modules plus root\. "
                      r"Transitive axioms: \[(.*?)]", replay)
    require(audit and int(audit[2])+1 == len(modules) and set(audit[3].split(", ")) == allowed,
            "Transitive axiom audit did not match")
    local = int(audit[1])
    require(f"Checked {sum(expected.values())} statement and proof entries" in replay,
            "No complete claim audit")
    for log in (results, replay):
        for name in ("mainStatements_proof", "lemmaStatements_proof", "paperStatements_proof"):
            row = re.search(r"'VLF\." + name + r"' depends on axioms: \[(.*?)]", log)
            require(row and set(row[1].split(", ")) == allowed, f"Unexpected dependencies for {name}")
    require("VLFAlignment173.attainingFamily" in alignment, "Missing nonvacuity check")
    controls = read(records / "negative-controls.log")
    require(controls.count("by a type mismatch") == 6 and "All six changed targets" in controls,
            "Negative controls incomplete")
    end = re.search(r"success: modules=(\d+) stored=(\d+) excludedUnsafeOrPartial=0 added=(\d+) "
                    r"projectAxioms=0 sharedTheoremsRechecked=(\d+)", replay)
    require(end and int(end[1]) == len(modules) and int(end[2]) == local+int(end[4])
            and int(end[4]) == replay.count("shared-theorem-rechecked:") and int(end[3]) > 0,
            "Inconsistent lean4lean counts")
    require("Verified source and object hashes" in replay, "Replay stability check missing")
    a = re.search(r"Root object SHA-256 ([A-F0-9]{64})", replay)
    b = re.search(r"Root object SHA-256 ([A-F0-9]{64})", external)
    require(a and b and a[1] == b[1], "Different compiled root objects")
    require(f"All {local} requested project declarations are present" in external,
            "Export inventory mismatch")
    full = re.search(r"Distinct exported declarations including dependencies: (\d+)", external)
    require(full and f"Checked {full[1]} declarations with no errors" in external
            and "nanoda_bin exit code 0" in external, "Nanoda failure")
    for name in ("con-leche", "con-ron"):
        require(re.search(name + r": accepted \d+ declarations \(--verified\)", external)
                and name + " exit code 0" in external, f"Missing {name} verified acceptance")
    digest = re.search(r"NDJSON SHA-256 ([A-F0-9]{64})", external)
    require(digest and f"Verified unchanged sources, objects and NDJSON SHA-256 {digest[1]}" in external,
            "Export stability check missing")
    print(f"Saved checks agree on {local} VLF declarations across {len(modules)} modules.")
    print(f"Lean, lean4lean, Nanoda, con-leche and con-ron passed. Export SHA-256 {digest[1]}.")


def dependencies(live):
    packages = json.loads(read(root / "lake-manifest.json"))["packages"]
    pinned = {p["name"]: p["rev"] for p in packages}
    saved = read(records / "dependencies.txt").splitlines()
    require(sorted(saved) == sorted(f"{n} {h} clean" for n, h in pinned.items()),
            "Saved package revisions differ from the Lake manifest")
    if live:
        for name, commit in pinned.items():
            folder = root / ".lake" / "packages" / name
            def git(*args):
                return subprocess.check_output(["git", "-C", str(folder), *args], encoding="utf8").strip()
            require(git("rev-parse", "HEAD") == commit, f"Revision mismatch: {name}")
            require(not git("status", "--porcelain"), f"Modified package: {name}")
        print(f"Confirmed {len(pinned)} pinned, clean dependency checkouts.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true", help="Reprint and compare the current compiled statements")
    args = parser.parse_args()
    snapshot()
    dependencies(args.live)
    modules = inventory()
    evidence(modules)
    if args.live:
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Inspect.lean"], cwd=root, check=True,
                             stdout=subprocess.PIPE, encoding="utf8")
        require(run.stdout == read(records / "statements.txt"), "Fresh statement listing differs")
        print("The current compiled statement listing matches the saved listing.")


if __name__ == "__main__":
    main()
