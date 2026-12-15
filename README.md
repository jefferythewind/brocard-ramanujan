# Weighted height bounds and the Brocard–Ramanujan equation

**Research draft for review · 15 December 2026**

[Paper (PDF)](paper/Weighted-coprime-sums.pdf) · [TeX source](paper/Weighted-coprime-sums.tex) · [Lean statements](formalization/lean/Audit.lean) · [Verification guide](formalization/README.md) · [Audit records](formalization/audit/README.md)

## The bound

Let $B=A+C$ for pairwise coprime positive integers with $A\ge C$. Write $R(k)$ for the product of the distinct primes dividing $k$, and $P_j(k)$ for the product of primes that occur in $k$ with exponent exactly $j$. With $F=AB$, our estimate is

$$
\log B < \tfrac{7}{2}\log R(F) + 2\log P_1(F) + 5\log P_1(C) + \tfrac{5}{2}\log P_2(C) + 43.
$$

Every prime of multiplicity three or higher in the gap $C$ drops out of the two gap terms. In particular, these terms vanish for a cube gap.

The proof uses OpenAI’s cyclic height inequality at $q=3$. Applying it to each signed orientation separately gives the constant 43. Using both orientations in [one comparison](formalization/lean/TwoPoint.lean) gives 48.

## The factorial application

At $C=1$, a solution to $n!+1=m^2$ with $n\ge 2$ gives consecutive factors $A=(m-1)/2$ and $B=(m+1)/2$ of $n!/4$. The weighted bound gives $n<713000$. Florent Tariolle’s finite certificate then yields exactly the nonnegative pairs $(4,5)$, $(5,11)$ and $(7,71)$.

The formal proof uses [OpenAI’s Lean development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) and [Tariolle’s finite proof](https://github.com/Tariolle/brocard-ramanujan/tree/72a35d0473368e01b87cd0dd2b2bf1409cc1ddaf/lean). See [the comparison with related work](formalization/METHOD.md) for the overlap with Tariolle, Berish, Li and Goel. We make no claim of priority.

## Verification

See the [setup requirements](formalization/README.md) before running the source check from the repository root.

```bash
bash formalization/verify.sh
```

The [build log](formalization/audit/build.log) records the exact theorem types and axiom lists. The [fresh kernel replay](formalization/audit/replay.log) checked 120,903 declarations for the main bound and classification. The [audit notes](formalization/audit/README.md) distinguish that run from checks of the simultaneous version and describe the limits of the recorded tests.

The [Python and C++ checks](checks/) separately cover the finite range through one million. The Lean proof does not depend on these programs. Run `sha256sum -c SHA256SUMS` to check the files in this snapshot.

## Request for review

We welcome references to earlier inequalities that imply these coefficients for arbitrary coprime gaps, and independent checks of the formal statements and reproducibility. Please open an issue with any corrections.

The human contributor chose the problem and directed the research strategy. ChatGPT developed the estimates, wrote the new formalization and manuscript, and ran the checks. The paper has not been peer reviewed.
