"""Confirm that the closed Lean export contains every requested VLF declaration."""
import json
from pathlib import Path

folder = Path(".lake")
targets = set((folder / "fresh-nanoda-targets.txt").read_text(encoding="utf8").splitlines())
if not targets:
    raise SystemExit("Empty VLF declaration inventory")

names = {0: ""}
present = set()
axioms = set()
with (folder / "fresh-vlf-proof.ndjson").open("rb") as stream:
    for line in stream:
        if line.startswith(b'{"in":'):
            obj = json.loads(line)
            component = obj.get("str", obj.get("num"))
            prefix = names[component["pre"]]
            part = str(component.get("str", component.get("i")))
            names[obj["in"]] = f"{prefix}.{part}" if prefix else part
        elif line.startswith((b'{"def":', b'{"thm":', b'{"opaque":', b'{"quot":', b'{"axiom":')):
            kind, payload = next(iter(json.loads(line).items()))
            name = names[payload["name"]]
            present.add(name)
            if kind == "axiom":
                axioms.add(name)
        elif line.startswith(b'{"inductive":'):
            group = json.loads(line)["inductive"]
            for key in ("types", "ctors", "recs"):
                present.update(names[entry["name"]] for entry in group[key])

missing = targets - present
if missing:
    raise SystemExit(f"{len(missing)} requested project declarations absent: {sorted(missing)[:12]}")
unapproved = axioms - {"propext", "Classical.choice", "Quot.sound"}
if unapproved:
    raise SystemExit(f"Unexpected exported axioms: {sorted(unapproved)}")
print(f"All {len(targets)} requested project declarations are present in the Nanoda export.")
print(f"Distinct exported declarations including dependencies: {len(present)}")
print(f"Exported axioms: {', '.join(sorted(axioms))}")


