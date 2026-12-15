# A weighted height estimate for coprime sums

Lean 4.34.1 · 15 December 2026 · Research code for review

The formal statements are in [lean/Audit.lean](lean/Audit.lean). This project uses OpenAI’s cyclic inequality and Florent Tariolle’s finite certificate. The large bound in this project follows from a variable-gap estimate proved here. The project does not import any other author's final classification. No priority or peer-review claim is made.

## The mathematical statements

For pairwise coprime positive integers $A,B,C$ with $B=A+C$ and $A\ge C$, let $F=AB$. Write $R(F)$ for the product of distinct prime divisors and $P_j(F)$ for the product of primes of exact multiplicity $j$. Empty products equal one.

$$
\log B < \tfrac72\log R(F)+2\log P_1(F)
          +5\log P_1(C)+\tfrac52\log P_2(C)+43.
$$

The direct version `Audit.height` uses explicit finite sums of natural logarithms. Its equivalent packaged version is `Weighted.sharpened`. A prime whose exponent in the gap is at least three makes no contribution to these last two prime sums.

`Weighted.weighted` and `Weighted.refined` give the two original bounds with constant 52. The first suffices for `Weighted.cutoff`, which says every solution of the factorial equation has $n<713000$. Combining it with the finite certificate gives `Audit.brocard` over the natural numbers, including zero.

$$
n!+1=m^2 \iff (n,m)\in\{(4,5),(5,11),(7,71)\}.
$$

The sharper proof uses two separate orientations with parameter $q=3$. [TwoPoint.lean](lean/TwoPoint.lean) and [JointAudit.lean](lean/JointAudit.lean) also verify the original grouped construction in one comparison, with 48 in place of 43. Each route reaches the same classification. Both use the cyclic comparison theorem in the Lean development of Beal’s conjecture. See [METHOD.md](METHOD.md) for the proof and its relation to other work.

The [local audit record](audit/README.md) distinguishes compilation, per-module kernel replay, the main proof’s fresh replay and the combined conditional check. The Git download wrapper was syntax-checked. The recorded builds used pre-fetched sources and the pinned Mathlib cache.

## Verify from source

Use a fresh directory on Linux with a working Lean installation via elan, Git, curl, a C toolchain and Python 3.10 or newer. The supplied lean-toolchain pins the compiler. Run from this directory.

```bash
bash verify.sh
```

The script downloads pinned sources, obtains the official Mathlib cache and runs the proof in a temporary directory. The build can take substantial time and disk space. Set `JOBS=2` to reduce concurrency. The final success message is `PASS: full Audit.height and Audit.brocard`. Read the printed statements and inspect the axiom reports. The final two theorems have no assumed height bound, conjecture, cutoff or certificate premise.

For a quicker first pass, run `bash verify.sh bridge`. This checks 26 source modules and the implications from the cyclic inequality through the cutoff. It omits the proof of the spectral inequality and the finite computation. Its success message explicitly says “conditional bridge only”.

### Existing source checkouts

If you already have the pinned dependencies, prepare Mathlib by running `lake exe cache get` in its checkout. The steps below require no additional network access. Supply paths to the specified roots.

```bash
python3 -I verify.py --mathlib /path/to/mathlib4 \
  --oai /path/to/openai-math/lean \
  --tariolle /path/to/brocard-ramanujan/lean --jobs 3 --replay
```

The complete dependency graph has 863 source modules outside the Mathlib cache. It contains 806 OpenAI modules, 43 generated certificate modules, two certificate checking modules by Tariolle and twelve local modules. The verifier compares SHA-256 digests for external proof sources, the certificate generator, every generated certificate file and the Mathlib manifest. The generator is run as Python code. Inspect it before running the verifier on your machine.

### What to inspect

1. Read [Audit.lean](lean/Audit.lean) first to see exactly what the kernel is asked to check. The statement in [Targets.lean](lean/Targets.lean) alone is a definition of a proposition.
2. Inspect [Final.lean](lean/Final.lean) for the proof of the height input and its use in the final theorems. See [Classification.lean](lean/Classification.lean) for the precise dependency on the finite calculation.
3. Look for the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects missing or unexpected axiom reports. An axiom list alone does not expose assumptions appearing as theorem arguments. Inspect the type too.
4. With `--replay`, [ReplayAudit.lean](ReplayAudit.lean) collects all constants reachable from the selected answers, verifies the expected dependencies and sends the proof graph to an empty Lean kernel environment. This is a second check with Lean's own kernel. It shares the compiler and kernel implementation. The project does not independently rebuild all of Mathlib or verify mathematical priority.

## Source pins and credit

- [OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) supplies the spectral inequality, cyclic comparison, jet lemmas, degree-six helpers and numerical tactics. The proof uses an internal theorem of the Beal development. It never assumes a Beal or abc conclusion.
- [Florent Tariolle](https://github.com/Tariolle/brocard-ramanujan/tree/72a35d0473368e01b87cd0dd2b2bf1409cc1ddaf/lean) supplies the finite certificate and its soundness proof. His related signed proof was consulted for the organization of local estimates and factorial comparisons.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its pinned dependencies supply the underlying formal library.
- [Alex Berish](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan) also uses a fresh kernel replay of selected proof dependencies. His proof is separate.
- The human contributor directed the problem and research strategy. ChatGPT developed the estimates, wrote the new formalization and scripts, and performed the local checks. Review is invited for the mathematics, interpretation and literature comparison.
