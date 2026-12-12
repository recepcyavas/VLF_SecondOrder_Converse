"""Reject changes to six manuscript formulas by direct application of the original proofs."""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
source = (root / 'review/AlignmentChecks.lean').read_text(encoding='utf8')
changes = [
    ('(52)', '0 ≤ ε ∧ ε ≤ 1-1/(m:ℝ)', '0 ≤ ε ∧ ε < 1-1/(m:ℝ)'),
    ('(25)', 'n*capacity W+binEntropy e', 'n*capacity W-binEntropy e'),
    ('(34), (36)', '1/2 < 1 - peak (terminal', '1/2 ≤ 1 - peak (terminal'),
    ('(49)', '(maxKL W).toReal - (ejs p Q).toReal', '(ejs p Q).toReal - (maxKL W).toReal'),
    ('(110)', '(ejs p (W ∘ x)).toReal - mutualInfoOf p (W ∘ x)',
        'mutualInfoOf p (W ∘ x) - (ejs p (W ∘ x)).toReal'),
    ('(112)', 'lambdaMin W^3*r^2', 'lambdaMin W^2*r^2'),
]
ranges = []
for locator, original, modified in changes:
    if source.count(original) != 1:
        raise SystemExit(f'Missing or ambiguous expression at {locator}')
    where = source.index(original)
    lo = source.count('\n', 0, where) + 1
    hi = source.count('\n', 0, source.index('\nexample ', where)) + 1
    ranges.append((locator, lo, hi))
    source = source.replace(original, modified)
with tempfile.TemporaryDirectory(dir=root/'.lake') as scratch:
    file = Path(scratch)/'ChangedFormulas.lean'
    file.write_text(source, encoding='utf8')
    run = subprocess.run(['lake','env','lean',str(file.relative_to(root))], cwd=root,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
errors = re.findall(r'ChangedFormulas\.lean:(\d+):\d+: error: ([^\n]+)', run.stdout)
if run.returncode == 0 or len(errors) != len(changes) or run.stdout.count('error:') != len(changes):
    raise SystemExit(run.stdout)
for (locator, lo, hi), (line, msg) in zip(ranges, sorted(errors, key=lambda x: int(x[0]))):
    if not (lo <= int(line) <= hi and 'type mismatch' in msg.lower()):
        raise SystemExit(run.stdout)
    print(f'{locator} rejected at line {line} by a type mismatch')
print('All six changed targets were rejected at the expected proof applications.')
