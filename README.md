# VLF Second-Order Converse

This repository contains the Lean 4 formalization of *A Tight Second-Order Converse Bound for Variable-Length Feedback Codes* by Recep Can Yavas. It covers the uniform achievability and converse bounds, their matching second-order expansion, the necessary properties of asymptotically optimal codes, and the exact minimum expected decoding time for the binary erasure channel.

The statements use natural logarithms. For a positive-capacity discrete memoryless channel with finite maximum row divergence $C_1$, the expansion in Theorem 1 is

$$
\log M^\ast(N,\epsilon_N)
= \frac{NC}{1-\epsilon_N} - \frac{C}{C_1} A_N + o(A_N),
\qquad A_N = \max\{\log N,\log(1/\epsilon_N)\}.
$$

The error probabilities satisfy $0<\epsilon_N\leq\bar\epsilon<1$ and $\log(1/\epsilon_N)\leq (C_1-\eta)N$ for a fixed $0<\eta<C_1$. The Lean statement makes the order of the quantifiers explicit. The proof uses [four results from the literature](#results-used-from-the-literature) as hypotheses.

## Check the proofs

Install Git and [elan](https://github.com/leanprover/elan). Clone the repository using a GitHub account with read access. The commands work in PowerShell and in a Unix shell.

```sh
git clone https://github.com/recepcyavas/VLF_SecondOrder_Converse.git
cd VLF_SecondOrder_Converse
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Verify.lean
```

Elan reads [lean-toolchain](lean-toolchain). Lake fetches the revisions in [lake-manifest.json](lake-manifest.json) and downloads the mathlib cache. The first local build compiles the proof modules. Later builds reuse the contents of `.lake/`. The commands above treat warnings as errors during both compilation and the axiom audit.

[Verify.lean](Verify.lean) checks that the root imports every source module, audits transitive axioms and checks a proof at each of the 77 goal types. The audit rejects proof placeholders, additional axioms, and unsafe or partial declarations in the proof project. It also checks the declarations and their source modules in the [statement index](verification/targets.tsv).

To compile only the main converse and its dependencies, run

```sh
lake build +VLFProof.UniformConverseProofs
```

## Proof declarations

The table uses the numbering in v1.7.3. [VLFProof.lean](VLFProof.lean) collects the main results in `VLF.paperStatements_proof`. The [compiled statements](verification/statements.txt) include the definitions, literature hypotheses and additional proof signatures.

| Result | Lean declaration | Proof |
| --- | --- | --- |
| Definition 1 and (21), equivalence of the feasible message counts | `VLF.DefinitionOne.sizes_eq_manuscript` | [ManuscriptLawProofs](VLFProof/ManuscriptLawProofs.lean) |
| Theorem 1, uniform converse | `VLF.uniformConverse_proof` | [UniformConverseProofs](VLFProof/UniformConverseProofs.lean) |
| Theorem 1, achievability and matching expansion | `VLF.fundamentalExpansion_proof` | [MainExpansionProofs](VLFProof/MainExpansionProofs.lean) |
| Corollary 1, fixed, polynomial and exponential error | `VLF.fixedError_of_uniform`, `VLF.polynomialError_of_uniform`, `VLF.exponentialError_of_uniform` | [RegimeExpansionProofs](VLFProof/RegimeExpansionProofs.lean) |
| Reliability function and moderate deviations | `VLF.Operational.burnashevAll_proof`, `VLF.Operational.moderateAll_proof` | [AllIndexRegimeProofs](VLFProof/AllIndexRegimeProofs.lean) |
| Theorem 2, first- and second-order structure | `VLF.optimalCodeStructure_proof` | [SecondOrderStructureProofs](VLFProof/SecondOrderStructureProofs.lean) |
| Theorem 3, attained minimum on the binary erasure channel | `VLF.BEC.minimumLength_proof` | [VLFProof](VLFProof.lean) |
| Lemmas 1–7 | `VLF.lemmaStatements_proof` | [VLFProof](VLFProof.lean) |

The model permits a decision at time zero. A path on which decoding never occurs has infinite stopping time and no decision. The [code correspondence](VLFProof/CodeEquivalenceProofs.lean) preserves mean time, error and posterior probabilities. [Carathéodory’s theorem](VLFProof/SeedReductionProofs.lean) reduces the finite seed mixture to at most three values while preserving mean time and error.

The converse uses the [stopped Rényi bound](VLFProof/RenyiProofs.lean), [terminal concentration](VLFProof/ConcentrationProofs.lean) and [stopped drift comparison](VLFProof/StoppedRegimeProofs.lean). The erasure-channel proof combines the [pathwise prefix bound](VLFProof/BECPathwiseProofs.lean), [stopped reception count](VLFProof/BECStoppedCountProofs.lean) and [time-zero mixture](VLFProof/BECMixtureProofs.lean).

## Dependencies

| Component | Pinned version | Role |
| --- | --- | --- |
| [Lean and Lake](https://github.com/leanprover/lean4/releases/tag/v4.36.0) | Lean 4.36.0 | Compiler, kernel and build system |
| [Matteo Nerini’s InfoTheoryLib](https://github.com/matteonerini/infotheorylib/tree/954e935d696f66d5402fc0fcf6126829d8da4dff) | `954e935d696f66d5402fc0fcf6126829d8da4dff` | Finite probability, feedback laws, capacity, entropy, Fano’s inequality and prefix codes |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Measure theory, martingales, convexity and asymptotics |

The [Lake configuration](lakefile.toml) pins InfoTheoryLib. The [manifest](lake-manifest.json) pins mathlib and every transitive dependency. The independent kernel replay and the additional Python checks are optional. See [verification instructions and results](verification/RESULTS.md).

## Results used from the literature

The following propositions are explicit arguments to the assembled proofs. Lean checks that the hypotheses at each application hold and derives the paper’s conclusions from them. Only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound` appear in the transitive axiom audit.

| Lean hypothesis | Published result used |
| --- | --- |
| [VLF.Ach.yavasTanInput](VLFProof/Achievability.lean) | [Yavas and Tan, Theorem 1](https://doi.org/10.1109/TIT.2025.3541629), (15)–(20), (65), (82)–(84). Finite-parameter coding bound with a finite seed. |
| [VLF.sibsonInput](VLFProof/Drift.lean) | [Sibson, Theorem 2.2 and Corollary 2.3](https://doi.org/10.1007/BF00537520). Evaluation of the information radius at a dominating output distribution. |
| [VLF.ejsInput](VLFProof/Drift.lean) | [Naghshvar, Javidi and Wigger, Lemma 2](https://doi.org/10.1109/TIT.2015.2401004). The JS–EJS inequality and the posterior log-odds identity. |
| [VLF.BEC.devassyZeroInput](VLFProof/BEC.lean) | [Devassy et al., Theorem 3](https://doi.org/10.1109/ITW.2016.7606801), (13) at zero error. Existence of a transmitting code with the cited mean upper bound. |

The uniform converse uses only the Sibson and EJS inputs. The proof of the erasure-channel converse uses none of these four inputs. Its achievability proof combines the zero-error code with immediate guessing and verifies the resulting mean and error.

## Verification

The clean Windows build compiled all **93 modules** without warnings. The audit checked **1,594 project declarations**. The lean4lean replay reported zero exclusions. Nanoda, con-leche and con-ron accepted the same export with its transitive dependencies.

[Verification record](verification/RESULTS.md) · [Build and lean4lean replay](verification/current-replay.log) · [Export checks](verification/external.log) · [Linux workflow](.github/workflows/verify.yml)
