# What was checked locally

The build used Lean 4.34.1 on Linux with the pinned Mathlib binary cache. The upstream Lean sources were downloaded as archives. Compilation ran in stages, preserving compiled dependency files between stages. The two build logs for upstream sources also include the separate check of Tariolle’s classification, which shares the spectral development with this project.

| Record | Scope |
|---|---|
| upstream-first.log | Standalone finite certificate and Tariolle’s conditional comparison |
| upstream-rest.log | Remaining OpenAI sources, attachment of the comparison and Tariolle’s final classification |
| bridge-build.log | Isolated compilation of 25 modules and a leanchecker pass on the seven new modules in the shorter build |
| bridge-kernel.log | Fresh kernel replay for the implications from the cyclic comparison |
| verify-bridge.log | Separate run of the Python verifier with the shorter proof and fresh kernel replay |
| leanchecker.log | Per-module checks of the first ten modules using Lean’s leanchecker |
| build.log | Compilation and type and axiom reports for the first ten modules |
| replay.log | Replay of 120,903 declarations in a fresh kernel environment for the 43 bound and classification. The exact checking program is ReplayMain.lean |
| joint.log | Subsequent compilation of the simultaneous version with 48 and its complete classification |
| leanchecker-joint.log | Per-module kernel replay for TwoPoint and JointAudit |
| verify-both.log | Isolated 26-module build of both reductions and fresh replay of 37,384 declarations, conditional on the global input |

The full empty-environment check recorded here covered the main proof before the simultaneous version was added. The latter compiled and passed per-module replay. Both conditional deductions were replayed together in a fresh environment. The current verifier requests both final versions in a combined fresh replay. That combined full invocation has not been timed or tested here. Counts in the earlier logs describe their respective scopes.

The new proof graph includes only the finite-certificate portion of Tariolle’s project. External proof sources are identified by SHA-256 in pins.json. The project files are covered by the root SHA256SUMS. The verifier recreates the proof from checked source inputs in a temporary directory. The shell wrapper for fetching fresh Git checkouts was syntax-checked. The archived build records come from the direct Lean commands on pinned sources, not an end-to-end test of that Git download wrapper. The external comparison and the full new proof use the same Lean implementation. Neither check is a peer review.

The compiler reports print `Weighted.cutoff`, `Weighted.indices` and `Audit.brocard` in full. The expanded statement of `Audit.height` shows the actual hypotheses. Compare those propositions with the question before reading the axiom list. An implication can have the same three standard axioms as an unconditional theorem.
