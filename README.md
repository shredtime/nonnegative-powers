# Prescribing which powers of a polynomial have nonnegative coefficients

**Tyler Mills** · Mathematical preprint · Theorem 1 verified in Lean 4 · v1.0.2 · Preprint dated 22 December 2026

[![DOI 10.5281/zenodo.25589761](https://zenodo.org/badge/DOI/10.5281/zenodo.25589761.svg)](https://doi.org/10.5281/zenodo.25589761)

Choose a finite list of exponents at which you want a negative coefficient to occur. Can **one polynomial** have a negative coefficient at exactly those powers?

Yes, **if and only if the remaining positive exponents are closed under addition**. The polynomial can be monic with integer coefficients and constant term one. At every allowed power, all coefficients from the constant term to the leading term can be made strictly positive.

[Read the paper](paper.pdf) · [Read online](paper.md) · [Find the Lean theorem](GateLean/SemanticAudit.lean#L11-L17) · [Follow the proof](FORMALIZATION.md) · [Reproduce the checks](VERIFICATION.md)

## A square, a cube and a fifth power

Consider the polynomial

```math
p(x)=1+2x-x^2+2x^3+x^4.
```

Its square has no negative coefficients. The negative sign returns in the cube, where $[x^6]p^3=-7$. By the fifth power every coefficient is positive.

![Coefficient signs by degree for the first five powers. Negative entries occur only at degree 2 in the first power and degree 6 in the cube. The square has two zeros.](examples/signs.png)

Multiplying the square and fifth power in all possible combinations accounts for every positive exponent except **1 and 3**. This settles the entire infinite sequence for this quartic. The theorem solves the inverse problem for every admissible list of exceptions.

## Theorem 1 · Realization

For a nonzero polynomial $p$, write

```math
\mathcal P(p)=\{n\ge 1 : [x^k]p(x)^n\in\mathbb R_{\ge 0}\ \text{for all } k\ge 0\}.
```

Here $n$ and $k$ are integers. Multiplication gives the necessary condition

```math
m,n\in\mathcal P(p)\quad\Longrightarrow\quad m+n\in\mathcal P(p).
```

Conversely, let $S$ be a set of positive integers closed under addition and missing only finitely many positive integers. Equivalently, adjoining zero to $S$ gives a **numerical semigroup**. There exists a monic $B\in\mathbb Z[x]$ of positive degree with $B(0)=1$ such that

```math
\mathcal P(B)=S,\qquad [x^k]B^r>0\quad(r\in S,\ 0\le k\le r\deg B).
```

If $F$ is the largest missing exponent, the construction has degree $10F(300F+1)-1$ and uses $O(F)$ bits per coefficient. For every missing positive exponent $r$, it tells us exactly where to find a negative coefficient.

```math
[x^{K_r}]B^r<0,\qquad K_r=2r+10F(150Fr+1).
```

When there are no gaps, take $B=1+x$.

## What can one power tell us about another?

Suppose $p^4$ and $p^7$ have nonnegative coefficients. Multiplication forces the same conclusion for $p^{11}$. Does it force it for $p^{17}$?

**No.** The integers 18, 19, 20 and 21 are sums of fours and sevens. Adding fours covers every larger integer. Yet 17 cannot be written as such a sum. Theorem 1 realizes exactly the positive sums of fours and sevens as the allowed exponents. For that polynomial, the seventeenth power still has a negative coefficient.

More generally, **a list of successful tests forces another exponent precisely when that exponent is a sum of tested exponents**, allowing repetitions and with no degree bound imposed. To see the converse, suppose $n$ is missing from those sums. Adjoin every integer greater than $n$ to the positive sums. The resulting set is additive and cofinite, so Theorem 1 supplies a polynomial that passes every listed test and fails at $n$.

## How the construction works

Write $B=T+U$. The signed term $U^r$ supplies a negative coefficient at a known degree. The weights in $T$ encode the allowed exponents. At those powers, $T^r$ dominates the signed contribution. At a gap, too little weight reaches the chosen degree to erase the negative sign.

The difficulty is controlling the mixed terms in every coefficient at once. A cancellation estimate for two binomial polynomials bounds their combined contribution by one eighth of the corresponding coefficient of $T^r$ through exponent $2F+1$. Multiplication then covers the remaining powers. [Sections 3–5](paper.md#3-the-polynomial) give the construction and estimates.

## The theorem in Lean

The [main declaration](GateLean/SemanticAudit.lean#L11-L17) in Lean 4.36.0 chooses the polynomial **before** quantifying over exponents.

```lean
theorem universal_positive_powers (S : ℕ → Prop)
    (hz : ¬ S 0) (ha : ∀ i j, S i → S j → S (i + j))
    (hc : ∃ b : ℕ, ∀ n, b < n → S n) :
    ∃ p : ℤ[X], p.Monic ∧ 0 < p.natDegree ∧ p.coeff 0 = 1 ∧
      (∀ n, (0 < n ∧ ∀ k : ℕ, 0 ≤ (p ^ n).coeff k) ↔ S n) ∧
      (∀ n, S n → ∀ k : ℕ, k ≤ n * p.natDegree → 0 < (p ^ n).coeff k) :=
  universality S ⟨hz, ha, hc⟩
```

The [quantitative declaration](GateLean/SemanticAudit.lean#L19-L34) also gives the polynomial, degree, coefficient bound and negative indices. The [archived kernel replay](verification/replay.txt) reports exactly `propext`, `Classical.choice` and `Quot.sound` for both results. See the [proof guide](FORMALIZATION.md) for the correspondence with the paper.

## Relation to earlier work

[Handelman's theorem](https://www.math.uni-konstanz.de/~schweigh/publications/semiring.pdf#page=18) says that for a real polynomial with $p(1)>0$, one power with nonnegative coefficients guarantees that all sufficiently high powers have nonnegative coefficients. [Michelen and Sahasrabudhe](https://doi.org/10.19086/da.18560) characterize eventual nonnegativity in terms of the polynomial itself.

The inverse question asks which exceptions can occur **before** eventual nonnegativity sets in. Combining Theorem 1 with Handelman's theorem gives the classification in [Corollary 2](paper.md#2-what-the-exponent-sets-can-be). Here $S$ ranges over the positive parts of numerical semigroups and $hS$ means scaling every element by $h$.

| Coefficients and normalization | Possible nonempty exponent sets |
| --- | --- |
| Real or integer, with $p(1)>0$ | $S$ |
| Real or integer, without normalization | $S$ or $2S$ |
| Complex | $hS$ for any positive integer $h$, equivalently every nonempty additive set of positive integers |

How small can the realizing polynomial be? When 1 is the only gap, the construction gives degree 3009. Under the monic integer, constant-term-one and strict positivity conditions, [Section 6](paper.md#6-the-first-gap-and-verification) shows that **degree five** is optimal in this case. The theorem gives an upper bound for arbitrary gap sets.

## Reading and checking the proof

- [Paper in PDF](paper.pdf) · [Online text](paper.md) · [LaTeX source](paper.tex)
- [Lean proof guide](FORMALIZATION.md) · [Build and replay](VERIFICATION.md) · [File digests](SHA3-256SUMS.txt)

With Python 3.10 or later, the first command constructs a polynomial with the same gaps as the opening quartic and tests it through exponent seven. The second verifies the release files and recomputes the [examples](examples/check.py).

```sh
python3 examples/check.py --gaps 1 3
python3 verify.py --examples
```

## Acknowledgment

I thank **Lumen**, the ChatGPT research assistant, for developing the classification argument in Section 2, checking the central coefficient estimate in Section 5 and helping write the paper.

## Research contributions and status

**Tyler Mills** directed the investigation and is the sole responsible author. OpenAI assistants contributed to the construction, proofs, Lean formalization, computations and exposition. The Lean proof covers Theorem 1. The classification and minimum-degree argument are proved in the paper. The preprint has not undergone external peer review. See [contributions and scope](CONTRIBUTIONS.md).

## Citation

Tyler Mills, *Prescribing which powers of a polynomial have nonnegative coefficients*, 22 December 2026. [Citation metadata](CITATION.cff) · [Version history](CHANGELOG.md) · [Third-party software](THIRD-PARTY.md)

## Licenses

The preprint, figures and explanatory text use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The original code uses [Apache 2.0](LICENSES/Apache-2.0.txt). See [license scope and attribution](LICENSE.md).
