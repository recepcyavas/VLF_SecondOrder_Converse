# Verification record

The checked source set comprises 92 modules under [VLFProof](../VLFProof/) and the [root module](../VLFProof.lean). The [release manifest](manifest.json) records the toolchain, package revisions and SHA-256 hashes. The Git configuration in [.gitattributes](../.gitattributes) preserves the original byte sequences across checkouts.

## Windows build and audit

| Check | Recorded result |
| --- | --- |
| [Lean 4.36.0 and Lake](current-replay.log) | Clean project build with cached pinned libraries. All 93 modules compiled with zero warnings. |
| [Axiom audit](../Verify.lean) | 1,594 distinct project declarations. No project axioms, proof placeholders, unsafe declarations or partial declarations. |
| [lean4lean](current-replay.log) | 1,610 stored entries, including 16 repeated generated theorems rechecked under fresh names. No exclusions. |
| [Nanoda](external.log) | All 1,594 project declarations present in the export. 64,242 declarations checked including dependencies. |
| [con-leche and con-ron](external.log) | Both accepted the same export in verified mode. Each reported 62,013 declarations. |

The build uses `lake --wfail build`. The audit and review commands also treat warnings as errors. The only transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The [result audit](result-audit.log) prints theorem signatures and dependencies. The four literature hypotheses appear as arguments of [the assembled theorem](../VLFProof.lean).

The [replay driver](KernelReplayDriver.lean) imports the external library base and passes the project declarations to [lean4lean](https://github.com/digama0/lean4lean/tree/23fd0341e823a332ce5df21a1897c8afcbf34471). Constructors and recursors are generated with their inductive declarations. This accounts for the difference between the stored entry count and the number of kernel additions.

[Export.lean](Export.lean) exports every distinct project declaration and its dependencies. [check_export.py](check_export.py) checks the inventory and allowed axioms. Nanoda and the two related checkers con-leche and con-ron count inductive blocks and generated declarations differently. The SHA-256 of their common input is recorded before and after verification.

## Statement checks

The warning cleanup was compared with commit c2edc88. The compiled types of all 844 named public declarations and the bodies of the 345 definitions agree up to bound-variable names. The comparison preserves the order and kinds of binders, including typeclass arguments. Proof terms were checked again by the kernels.

The count decreased from 1,595 to 1,594 because simplifying `finiteLaw_apply_singleton` removed a private, automatically generated simp lemma. No public declarations were removed or added.

Five helper arguments retain their types and positions but have new names. Calls using positional arguments are unchanged. For named arguments use `_hd` in `VLF.Early.log_likelihood_of_positive`, `_hα` in `VLF.sibson_root_sum_pos` and `VLF.sibson_tilt_support`, `_hp` in `VLF.likelihood_second_chiSq_moment`, and `_hS` in `VLF.relativeEntropy_sub_le_ratio_moments`.

The [index](targets.tsv) contains 77 goals, four literature inputs, three bundles and 181 supporting proof signatures. Each goal is checked against its proposition in [Verify.lean](../Verify.lean). The [worksheet](../review/AlignmentChecks.lean) tests 37 examples, including singular divergences, nontermination and the endpoints of the erasure-channel formula. It also constructs a family satisfying the second-order hypotheses under the cited inputs. [Worksheet output](alignment.log) · [Printed statements](statements.txt)

The [negative controls](negative_controls.py) change six formulas in a temporary worksheet. Each change produces a type mismatch at the original proof application. This tests the sensitivity of the statements. It does not establish that every modified statement is false. [Control results](negative-controls.log)

## Reproduction

Run the [standard build and audit](../README.md#check-the-proofs) first. The [Linux workflow](../.github/workflows/verify.yml) runs those checks on demand. The saved build results above are from Windows.

For independent replays on Windows use PowerShell 7.4 or later and Python 3.11. The export script uses LeanExport, the Lean C compiler, Nanoda, con-leche and con-ron from the pinned toolchain. The replay script obtains the pinned lean4lean checkout under `.lake/`.

```powershell
pwsh -NoProfile -File verification/replay.ps1
pwsh -NoProfile -File verification/external.ps1
pwsh -NoProfile -File verification/review.ps1
python verification/check.py --live
```

Run `python verification/check.py` to check the recorded hashes, declaration inventory and logs without invoking Lean. The `--live` option also verifies the installed dependency revisions and compares the current compiled statement listing with the saved listing.
