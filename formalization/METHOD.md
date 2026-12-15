# How the formal proof works

For $B=A+C$ with $A\ge C>0$ and pairwise coprime terms, the main result gives a bound in the multiplicities of the primes of $AB$ and of the gap $C$. The two central review questions are whether an existing inequality already gives the same coefficients and where the bound can help when the gap is greater than one.

## Two orientations

Write $x^2=A$, $y^2=B$, $u=y+x$ and $v=y-x$. Then $uv=C$. For the ratio $t=u/v$,

$$
t-1=2x/v,\qquad t+1=2y/v.
$$

Thus a prime dividing $A$ gives contact with one target, and a prime dividing $B$ gives contact with the other. Interchanging the signed inputs $(A,B)$ with $(-B,-A)$ keeps the difference $C$ and interchanges the targets up to inversion. This is the arithmetic reason why the result only needs the product $F=AB$. The code uses OpenAI’s signed representative of a primitive sum and applies the comparison separately to each orientation. Each application has a two-element envelope. The $q=3$ calculations appear in Rates.lean, Places.lean and Height.lean. In the grouped alternative, TwoPoint.lean uses the ordered pairs $(y+x,y-x)$ and $(ix+iy,ix-iy)$ with $i^2=-1$. The second ratio is $-t$. The union of their two envelopes has at most four elements and satisfies inverse stability. Both rows share the same cap. The Boolean index in the Lean theorem represents the two rows.

## What each prime contributes

The two lower bounds for the slopes are $2/3$ and $4/15$. For an exponent $j=v_p(F)>0$, the sum of the two credits, before the fixed allowances at 2 and 3, is

$$
\frac7{15}j-\frac{14}{15}-\frac8{15}\mathbf{1}_{j=1}.
$$

This gives $-1$ at exponent one and $0$ at exponent two. A simple prime costs extra. The sum of the slopes makes the expression independent of which factor contains the prime.

At a prime of $C$ the charge for each orientation is $2/3$ for exponent one, $1/3$ for exponent two and zero otherwise. For odd primes this reflects the difference between the valuations of $u$ and $v$. At 2 one needs separate estimates. Gap.lean checks the exceptional case of a single factor of 2, then treats the remaining cases with the upstream square-root estimate. Each orientation also pays a fixed $2\log 2+(9/4)\log 3$ to allow for small primes.

## The numerical constant

Let $L=\log B$. For $L\ge30$ the upper bound on each orientation is $L/3+1.64$. The product satisfies $\log F\ge 2L-\log2$. Averaging the credits and moving the $L$ terms to one side leaves the coefficient $2/15$ on $L$. After dividing by this coefficient, the additive term is at most

$$
\frac{15}{2}\left(1.64+2\log2+\frac94\log3+\frac7{30}\log2\right)<43.
$$

For one application with both rows the corresponding overhead is 2.34. This gives a constant strictly below 48. All terms on the right other than the constant are nonnegative, which handles $L<30$. This verifies the stronger target in Audit.lean. The formal proof also derives the earlier two statements with constant 52.

## Factorial specialization

For a large solution, $m=2a+1$, so $n!=4a(a+1)$. Apply the bound at $C=1$, with $F=a(a+1)$. Even the original estimate gives

$$
\log F < 7\log R(F)+4\log P_1(F)+104.
$$

The primorial bounds $R(F)$ by $4^n$. For $n\ge8$, a prime with exponent one in $F$ must exceed $n/2$. Those primes divide $\binom{n}{\lfloor n/2\rfloor}(n+1)$, which bounds $P_1(F)$ by $2^n(n+1)$. The exponential series gives $n^n/n!\le e^n$, so a necessary condition is

$$
n(\log n-1-18\log 2)<4\log(n+1)+104+\log 4.
$$

Factorial.lean disproves that inequality for every $n\ge713000$ using explicit rational bounds on the logarithms. The certificate by Florent Tariolle covers the remaining range and extends through $999999$. It is checked by reduction in the Lean kernel. Earlier Python and C++ checks are unnecessary in this proof.

## Comparison and credit

- [OpenAI’s degree-six calculation](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean) supplies the signed square-root construction, real-place estimate and supporting lemmas. [The original manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2871-L2903) already considers both orderings.
- [Tariolle](https://github.com/Tariolle/brocard-ramanujan/blob/491225cf9fd8034e25cce18759c22d0337097cbb/notes/erdos-398.tex) uses two orientations at $q=4$ and a cutoff of one million. The closest overlap is the handling of simple primes by the central binomial coefficient. His finite proof is reused here. This formalization was developed after consulting his work.
- [Berish](https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/Derivation.md) uses a different signed comparison and a periodic allowance with period twelve. His reported cutoff of 49,152 is smaller.
- [Linchen Li](https://github.com/Calibernus/Brocard-Ramanujan/blob/46914a909a5135c30c7564c7c4f38143a01b6fb9/paper/coprime.tex) treats general coprime shifts and charges a positive multiplicity $m$ by $\max(0,2-m/3)$. In our normalization the charge before rescaling is $\max(0,1-m/3)$ for $m>0$. The other terms and objectives differ. The smaller threshold alone gives no general dominance.

- [Dave Goel](https://github.com/david44hello/paper_brocard-factorial-powers/tree/646778369c2e33caba3d2d46bd16cac010273f0d) reports a separate twelfth-root argument for powerful numbers close to factorials and related equations.

For example, when $C$ is a cube our explicit gap term vanishes completely. The potential contribution for review is the particular symmetric estimate for arbitrary coprime sums, including its coefficients and range. We have not established novelty.
