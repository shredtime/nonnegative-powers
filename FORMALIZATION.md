# Theorem 1 in Lean

[Theorem 1](paper.md#theorem-1-realization) has two entry points in [SemanticAudit.lean](GateLean/SemanticAudit.lean). Both use natural-number indices and polynomials over the integers. To inspect them after building the project, use the following in a Lean file.

```lean
import GateLean.SemanticAudit

#check GateLean.universal_positive_powers
#check GateLean.shifted_positive_powers
#print axioms GateLean.universal_positive_powers
#print axioms GateLean.shifted_positive_powers
```

The [root module](GateLean.lean) already contains these commands. Its [compiler output](verification/build.txt) includes the definitions of the polynomials.

## Reading the quantifiers

In [`universal_positive_powers`](GateLean/SemanticAudit.lean#L11-L17), `S : ℕ → Prop` specifies which exponents belong to the set. The assumptions exclude zero, impose closure under addition and supply a cutoff above which every exponent belongs.

The existential quantifier over `p : ℤ[X]` precedes both universal statements. Thus one polynomial works for the entire set. The conclusions have different index ranges.

| Conclusion | Range | Reason |
| --- | --- | --- |
| Coefficientwise nonnegativity is equivalent to membership for positive powers | Every natural index | Coefficients above the degree are zero. The conjunct `0 < n` excludes the zeroth power. |
| Every allowed power has strictly positive coefficients | Zero through `n * p.natDegree`, inclusive | This includes the two endpoints and every intermediate degree. |

The [second declaration](GateLean/SemanticAudit.lean#L19-L34) takes the largest gap $F$ as input. It identifies the polynomial `B S F` and gives its exact degree, coefficient bound and an index within the degree range at which each forbidden power has a negative coefficient.

## From the construction to the theorem

| Step in the paper | What to inspect |
| --- | --- |
| Reduce to powers through $2F+1$ | [`finite_generators` and `exact_of_tests`](GateLean/Defs.lean#L50-L93) propagate strict positivity by multiplication. |
| Construct $B=T+U$ | [Definitions](GateLean/Defs.lean#L173-L190) specify the weights and substitutions. [Weights](GateLean/Weights.lean) and [Degree](GateLean/Degree.lean) control the coefficients and endpoints. |
| Bound the signed binomial row | [`pure_dom` and `pure_neg`](GateLean/Pure.lean#L71) give the absolute bound and a negative coefficient one place past the center. |
| Bound every mixed coefficient | [Cancellation](GateLean/Cancel.lean) feeds [the mixed estimate](GateLean/Mixed.lean#L60). Lean clears the denominator by multiplying the mixed part by eight. |
| Prove strict positivity at an allowed exponent | [`pass_bound` and `pass_strict`](GateLean/Pass.lean#L47) compare the power with the positive term throughout its degree range. |
| Find a negative coefficient at a gap | [Support](GateLean/Support.lean#L45) detects the extra multiple of $10F$. [Mass](GateLean/Mass.lean), [scalar bounds](GateLean/GapScalar.lean) and [the gap estimate](GateLean/Gap.lean#L63) control its contribution. |
| Combine both directions | [`exact_shift` and `quantitative`](GateLean/Universality.lean#L55) assemble the result. [`full_gate`](GateLean/Universality.lean#L103) handles the case with no gaps using $1+x$. |

## Checking the scope

The archived joint replay checks the local declarations against the Lean kernel with the pinned public dependencies. Both exported statements use exactly `propext`, `Classical.choice` and `Quot.sound`. See the [replay record](verification/replay.txt) and [reproduction instructions](VERIFICATION.md).

The classification in [Section 2](paper.md#2-what-the-exponent-sets-can-be), the degree minimum in [Section 6](paper.md#6-the-first-gap-and-verification) and the README's consequence about tests forcing other tests are mathematical arguments outside these two declarations.
