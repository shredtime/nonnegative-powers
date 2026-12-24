# Prescribing which powers of a polynomial have nonnegative coefficients

**Tyler Mills** · 22 December 2026 · [PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean proof guide](FORMALIZATION.md)

**Abstract.** For a fixed polynomial, the positive integers $`n`$ for which its $`n`$th power has nonnegative coefficients form an additive set. We prove that every cofinite additive set of positive integers occurs in this way. The realizing polynomial is monic, has integer coefficients and constant term one, and every prescribed power has strictly positive coefficients throughout its degree range. If $`F`$ is the largest omitted exponent, the construction has degree $`O(F^2)`$ and uses $`O(F)`$ bits per coefficient. We give the location of a negative coefficient for each omitted exponent. Together with a theorem of Handelman, this yields a classification of the possible exponent sets over the real and complex numbers.

## 1. The inverse problem

For a nonzero polynomial $`p\in\mathbb{C}[x]`$, write

```math
 \mathcal{P}(p)=\{n\in\mathbb{Z}_{>0}:[x^k]p(x)^n\in\mathbb{R}_{\ge0}\ \text{for every }k\ge0\}.
```

Here $`[x^k]`$ extracts the coefficient of $`x^k`$. Multiplication shows that $`\mathcal{P}(p)`$ is closed under addition. For a cofinite set of exponents, is this the only restriction?

Take $`p=1+2x-x^2+2x^3+x^4`$. Its square has nonnegative coefficients, yet $`[x^6]p^3=-7`$. Its fifth power has strictly positive coefficients. Since $`2`$ and $`5`$ generate all positive integers except $`1`$ and $`3`$, we have $`\mathcal{P}(p)=\mathbb{Z}_{>0}\setminus\{1,3\}`$.

![Signs for the first five powers of the quartic. The first power has a negative coefficient in degree 2 and the third power has one in degree 6.](examples/signs.png)

*Coefficient signs by degree. Blank entries lie past the degree.*

### Theorem 1. Realization

Let $`S\subseteq\mathbb{Z}_{>0}`$ be closed under addition with finite complement. There is a monic $`B\in\mathbb{Z}[x]`$ of positive degree with $`B(0)=1`$ and $`\mathcal{P}(B)=S`$. For $`r\in S`$ every coefficient of $`B^r`$ from degree zero to $`r\deg B`$ is strictly positive. If $`S`$ has largest gap $`F`$, we can take

```math
 \deg B=10F(300F+1)-1,\qquad \max_k |[x^k]B|\le 5\cdot 2^{320F}.
```

For this $`B`$, each positive $`r\notin S`$ satisfies

```math
 [x^{K_r}]B^r<0,\qquad K_r=2r+10F(150Fr+1).
```

## 2. What the exponent sets can be

A numerical semigroup is a subset of the nonnegative integers containing zero, closed under addition and with finite complement. We use its positive part $`S`$ throughout. For a positive integer $`h`$ write $`hS=\{hs:s\in S\}`$.

**Relation to earlier work.** Handelman [1] proved that if a real polynomial $`p`$ satisfies $`p(1)>0`$ and some power $`p^k`$, $`k\ge1`$, has nonnegative coefficients, then all sufficiently high powers are coefficientwise nonnegative. See Schweighofer [3, Theorem 22] for a proof in several variables. Michelen and Sahasrabudhe [2, Theorem 3] characterize eventual nonnegativity of real univariate polynomials by conditions on the polynomial itself. Our inverse problem specifies the entire exponent set in advance, including every finite exception, and asks for one polynomial realizing it.

### Corollary 2. Classification

As $`p`$ ranges over nonzero polynomials in one variable, the possible nonempty sets $`\mathcal{P}(p)`$ are as follows, with $`S`$ ranging over the positive parts of numerical semigroups.

| Class of polynomials | Nonempty exponent sets |
| --- | --- |
| Real, with $`p(1)>0`$ | $`S`$ |
| Real, without normalization | $`S`$ and $`2S`$ |
| Complex | $`hS`$ for all $`h\ge1`$ |

Both real rows have the same possibilities over the integers. In the last row every nonempty additive subset of $`\mathbb{Z}_{>0}`$ occurs. The empty set occurs even in the first row.

**Proof.** Suppose $`k\in\mathcal{P}(p)`$. Evaluation at one gives $`p(1)^k>0`$, since $`p^k`$ is nonzero. Put $`\zeta=p(1)/|p(1)|`$ and $`q=p/p(1)`$. Then $`q^k`$ is coefficientwise nonnegative. In particular $`q^k=\overline q^{\,k}`$, where conjugation acts on the coefficients. Factoring the difference of these powers in $`\mathbb{C}[x]`$ gives $`q=\omega\overline q`$ for a $`k`$th root of unity $`\omega`$. Evaluation at one gives $`\omega=1`$, so $`q`$ is real.

Since $`\zeta^k=1`$, its order $`h`$ is finite. Evaluation at one forces $`h\mid n`$ whenever $`n\in\mathcal{P}(p)`$. For such multiples the scalar $`p(1)^n`$ is positive. Thus $`\mathcal{P}(p)=\mathcal{P}(q)\cap h\mathbb{Z}_{>0}`$. By Handelman's theorem $`\mathcal{P}(q)`$ is cofinite. Dividing the intersection by $`h`$ gives an additive cofinite set. For real $`p`$ the only orders are $`1`$ and $`2`$.

Conversely, choose $`b\ge1`$ with every $`n\ge b`$ in $`S`$. The set $`T=hS\cup\{n:n\ge hb\}`$ is cofinite and additive, and its multiples of $`h`$ are precisely $`hS`$. Apply Theorem 1 to $`T`$ and multiply its polynomial by a primitive $`h`$th root of unity. The result has exponent set $`hS`$. For $`h=1,2`$ the scalar is $`1,-1`$, respectively.

Finally, divide any nonempty additive subset of $`\mathbb{Z}_{>0}`$ by its gcd. In the resulting set choose an element $`a`$. The occupied residues modulo $`a`$ form a subgroup, since each residue has finite order and the set is closed under addition. This subgroup is the whole group by the gcd condition. Adding multiples of $`a`$ to one representative per residue proves cofiniteness. For the empty set take $`1-x+x^2`$, whose $`n`$th power has linear coefficient $`-n`$. ∎

**Normalization matters.** The quartic in Section 1 has positive value at one. Negating it keeps all even exponents and removes every odd exponent. Multiplying it by a primitive cube root of unity keeps precisely the multiples of three from six onward.

## 3. The polynomial

If $`1\in S`$, take $`B=1+x`$. Otherwise $`S`$ has largest gap $`F\ge1`$. Define

```math
 D=2F+1,\quad G=S\cap[1,D],\qquad
 d=10F,\quad N=100F,\quad E=2^{20F}.
```

It suffices to establish strict positivity for $`B^r`$ when $`r\in G`$, and to find the stated negative coefficient for each gap. Indeed, for $`n>D`$ both $`F+1`$ and $`n-(F+1)`$ belong to $`S`$ and are smaller than $`n`$. The product of two polynomials positive throughout their degree ranges has the same property, since every degree in the product range is a sum of one degree from each range. Strong induction therefore suffices.

We construct $`B`$ as a sum $`T+U`$. The role of $`U^r`$ is to supply a negative coefficient at a known index. We choose the weights in $`T`$ so that $`T^r`$ dominates $`U^r`$ when $`r\in G`$ but contributes little at that index when $`r`$ is a gap. The main difficulty is to keep all the mixed terms small at every degree.

**Encoding the finite list.** In an auxiliary variable $`y`$ put

```math
 P(y)=(1+y)^{3N},\qquad R(y)=4^Ny^N(1-y)^N .
```

Give each residue $`0\le a<d`$ the weight

```math
 w_a=\begin{cases}
 4E & a=1,\\ E\,4^{\,2-g} & a=1+g,\quad g\in G,\\ 1 & \text{otherwise}.
 \end{cases}
 \qquad A(x)=\sum_{a=0}^{d-1}w_ax^a .
```

The second case has weight $`2^{20F+4-2g}`$, an integer since $`2\le g\le 2F+1`$. The distinguished residues $`1`$ and $`1+g`$ all lie strictly between $`0`$ and $`d-1`$. Define

```math
 T=A(x)P(x^d),\qquad U=E x^2R(x^d),\qquad B=T+U .\tag{1}
```

For $`0\le a<d`$ and $`0\le j\le 3N`$,

```math
 [x^{a+dj}]T=w_a\binom{3N}{j}.
```

Consequently $`T`$ is strictly positive through degree $`d(3N+1)-1`$ and both endpoint coefficients are one. The support of $`U`$ runs from $`2+dN`$ to $`2+2dN`$, strictly inside this interval. Bounding the two binomial rows by their absolute sums gives the required height bound $`4E\,2^{3N}+E\,4^N2^N=5\cdot2^{320F}`$.

**Why these residues?** All exponents occurring in $`U^r`$ lie in one residue class modulo $`d`$, namely $`2r`$. In $`A^r`$ the choice of indices

```math
 \underbrace{1,\ldots,1}_{r-1\ \mathrm{times}},\quad 1+r
```

gives index $`2r`$ with weight $`4E^r`$ whenever $`r\in G`$. At a gap, no choice using only distinguished residues can sum to $`2r`$, by additivity. Larger sums congruent to $`2r`$ modulo $`d`$ can still contribute. We bound their contribution separately. First we show that the mixed terms in $`(T+U)^r`$ are uniformly small.

## 4. Two binomial estimates

Write $`f\preceq g`$ for coefficientwise order of real polynomials and $`f\trianglelefteq g`$ if every coefficient of $`f`$ is bounded in absolute value by the corresponding coefficient of $`g`$. The latter comparison is preserved under simultaneous sums, products and substitution of $`x^d`$, by the triangle inequality and convolution.

### Lemma 3. The signed binomial row

For $`r\ge1`$ put $`u=Nr/2=50Fr`$ and $`Z=\binom{6u}{3u}`$. Then

```math
 R^r\trianglelefteq 2P^r,\qquad [y^{3u+1}]R^r\le -Z/2 .
```

**Proof.** At degree $`2u+i`$, $`0\le i\le2u`$, the ratio of the absolute coefficient of $`R^r`$ to the coefficient of $`P^r`$ is

```math
 b_i=\frac{4^{2u}\binom{2u}{i}}{\binom{6u}{2u+i}}.
```

The row is symmetric about $`i=u`$. For $`0\le i<u`$, we have $`b_{i+1}\ge b_i`$ because

```math
 (2u-i)(2u+i+1)-(i+1)(4u-i)=2u(2u-2i-1)>0.
```

For $`c_n=4^{-n}\binom{2n}{n}`$ we have $`b_u=c_u/c_{3u}`$. The ratio $`c_{n+1}/c_n=(2n+1)/(2n+2)`$ shows that $`c_n`$ decreases and $`n c_n^2`$ increases, the latter since $`(2n+1)^2-4n(n+1)=1`$. Thus $`1\le b_u\le\sqrt{3}<2`$. At the next index the sign is negative since $`u`$ is even, and the absolute coefficient is $`Zb_u u/(u+1)\ge Z/2`$. ∎

### Lemma 4. The mixed terms

For $`1\le r\le D`$ the mixed terms satisfy

```math
 M_r:=B^r-T^r-U^r\trianglelefteq \tfrac{1}{8} T^r .
```

**Proof.** The coefficients of $`4y(1+y)^3(1-y)`$ through degree six are $`(0,4,8,0,-8,-4,0)`$. Their absolute values are at most the corresponding coefficients of $`\tfrac{2}{3}(1+y)^6`$. Taking the $`N`$th power gives

```math
 PR\trianglelefteq (2/3)^N P^2 .
```

For $`1\le j<r`$ the choice of $`j-1`$ indices equal to one and one index $`j+1<d`$ in $`A^j`$ gives $`(2E)^{j-1}x^{2j}\preceq A^j`$, since $`w_{j+1}\ge1`$. Use the last binomial comparison on one $`PR`$ pair and Lemma 3 with exponent one on each remaining $`R`$. We obtain

```math
\begin{aligned}
 U^jT^{r-j}
 &\trianglelefteq (2/3)^N E^j\,2^{j-1}x^{2j} A^{r-j}P(x^d)^r\\ &\preceq (2/3)^N E\,T^r .
\end{aligned}
```

The sum of the binomial multiplicities is at most $`2^r`$, and $`8\cdot 2^r E\,2^N\le 2^{150F}\le 3^N`$ since $`r\le2F+1`$ and $`2^3\le3^2`$. This also covers $`r=1`$, when $`M_r=0`$. ∎

## 5. Prescribed signs

**Proof of Theorem 1.** For $`r\in G`$ the choice of indices in Section 3 gives

```math
 [x^{2r}]A^r\ge (4E)^{r-1}E\,4^{2-r}=4E^r .
```

Lemma 3 now gives $`2U^r\trianglelefteq 4E^r x^{2r}P(x^d)^r\preceq T^r`$. With Lemma 4 this implies $`\tfrac{3}{8} T^r\preceq B^r`$. This proves the required strict positivity.

Suppose instead that $`r`$ is a positive gap. Then $`r\le F`$. With $`u,Z`$ from Lemma 3 and $`K_r=2r+d(3u+1)`$, we have

```math
 [x^{K_r}]U^r\le -E^r Z/2 .\tag{2}
```

We bound the positive coefficient $`[x^{K_r}]T^r`$. Let $`H`$ be the part of $`A`$ supported on the distinguished indices $`1`$ and $`1+g`$ for $`g\in G`$. Geometric series give

```math
\begin{aligned}
 H(1)&\le 4E+16E\sum_{g\ge2}4^{-g}=16E/3,\\ H(2)&\le 8E+32E\sum_{g\ge2}2^{-g}=24E .
\end{aligned}
```

In particular, $`A(1)\le H(1)+d\le6E`$, since $`20F<2^{20F}`$. All coefficients of $`Q=P(x^d)^r`$ are at most $`Z`$. We split $`T^r=(A^r-H^r)Q+H^r Q`$.

**At least one ordinary index.** The coefficients of $`A^r-H^r`$ are nonnegative. Hence

```math
 [x^{K_r}](A^r-H^r)Q\le Z\big(A(1)^r-H(1)^r\big)
 \le Zrd(6E)^{r-1}<ZE^r/8 .
```

Indeed $`8rd6^{r-1}\le80F^2 6^{F-1}\le80\cdot2^{5F}<2^{20F}`$.

**Only distinguished indices.** Every occupied index of $`H^r`$ has the form $`i=r+v`$ with $`v\in S\cup\{0\}`$ by additivity. To contribute at $`K_r`$ it must have $`v\equiv r\bmod d`$, since $`Q`$ uses multiples of $`d`$. As $`0<r<d`$ and $`r\notin S`$, we have $`v\ge r+d`$, hence $`i\ge 2r+d`$. It follows that

```math
 [x^{K_r}]H^rQ
 \le Z\sum_{i\ge2r+d}[x^i]H^r
 \le Z\,\frac{H(2)^r}{2^{2r+d}}
 \le ZE^r\,\frac{6^r}{2^{10F}}< ZE^r/8 .
```

Thus $`[x^{K_r}]T^r<ZE^r/4`$. Combining Lemma 4 with (2), we get

```math
 [x^{K_r}]B^r < ZE^r\left(\frac{9}{32}-\frac12\right)<0.
```

This proves each claimed exclusion. The induction in Section 3 extends the finite list of positive tests to every exponent in $`S`$. ∎

**Why the congruence estimate matters.** For $`S=\{6,7,\ldots\}`$ we have $`F=5`$, $`d=50`$ and $`11\in G`$. Take $`r=5`$. Choosing the index $`12`$ in each of the five copies of $`H`$ gives total index $`60=2r+d`$. To reach $`K_r=187560`$ this term uses exactly the *central* coefficient of $`P^5`$, the largest possible one. An argument discarding all label sums greater than $`2r`$ would miss it. Evaluation at two above bounds the mass of those terms even in this case.

## 6. The first gap and verification

**A sharp small case.** When $`S=\{2,3,\ldots\}`$, the construction has $`F=1`$ and degree $`3009`$. The negative coefficient at degree $`1512`$ is

```math
 \binom{300}{151}-2^{220}\binom{100}{51}.
```

How small can the degree be? Require $`B\in\mathbb{Z}[x]`$ to be monic with $`B(0)=1`$, to have a negative coefficient, and to have strictly positive coefficients throughout the degree range of every power $`B^n`$ for $`n\ge2`$. The minimum degree is *five*. Indeed, direct multiplication shows that both the square and the cube of $`1+2x-x^2+3x^3+2x^4+x^5`$ have minimum coefficient one. These powers generate all exponents from two onward.

For the lower bound, positivity of the square forces the linear and penultimate coefficients of the polynomial to be positive, by inspection at the two ends. In degrees at most three this leaves no room for a negative coefficient. In degree four the polynomial would have to be $`1+ax-bx^2+cx^3+x^4`$ with $`a,b,c`$ positive integers. Strict positivity of the square in degrees three and five forces $`c>ab`$ and $`a>bc`$, impossible for $`b\ge1`$.

**Formal verification.** Theorem 1 is formalized in Lean 4 over the integers. The declaration `GateLean.universal_positive_powers` gives one polynomial for all exponents. The declaration `GateLean.shifted_positive_powers` identifies the polynomial in (1) and gives the degree, height bound and indices of negative coefficients. Both declarations include strict positivity at every degree from zero through $`r\deg B`$ for $`r\in S`$. Corollary 2 and the minimum-degree argument above are proved here on paper only.

**Examples.** The accompanying program `examples/check.py` uses integer arithmetic to check all admissible gap sets contained in $`\{1,2,3\}`$ through the finite range in Section 3. It also checks the quartic, the quintic and the sign at $`K_5`$ in the example at the end of Section 5.

**Acknowledgment.** I thank Lumen, the ChatGPT research assistant, for developing the classification argument in Section 2, checking the construction at the first possible carry, and helping to write this paper.

**Use of AI.** I directed the investigation and take responsibility for the manuscript. OpenAI assistants contributed to the construction, proofs, Lean formalization, computations and exposition.

## References

1. D. Handelman, *Polynomials with a positive power*, in *Symbolic Dynamics and its Applications*, Contemporary Mathematics **135**, American Mathematical Society, 1992, 229–230.
2. M. Michelen and J. Sahasrabudhe, [A characterization of polynomials whose high powers have non-negative coefficients](https://doi.org/10.19086/da.18560), *Discrete Analysis* **2020** (2020), Paper No. 20, 16 pp.
3. M. Schweighofer, [Certificates for nonnegativity of polynomials with zeros on compact semialgebraic sets](https://doi.org/10.1007/s00229-005-0568-z), *Manuscripta Mathematica* **117** (2005), 407–428. [Author's version, Theorem 22](https://www.math.uni-konstanz.de/~schweigh/publications/semiring.pdf#page=18).
