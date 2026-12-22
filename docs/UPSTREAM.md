# Classical inputs and the scope of formalization

The final theorem `EllipticFirstMoment.actual_first_moment_logarithmic_statement` retains the 16 named classical inputs listed below. These results, including the stated standard adaptations, are explicit theorem parameters and are not reproved in this project. Their full Lean definitions and the quantifiers in the final theorem appear in the [017 declaration output](../revision_20261222/verification_runs/revision-main-017/endpoints.log).

The tables identify both the original sources and the adaptations needed for the versions used here. The paper's elliptic curve mean estimates, covariance, conductor tail, dual terms, transfer, and parameter choices are supplied by project theorems; none is included among the classical inputs. See the [manuscript coverage](../PAPER_COVERAGE.md) and [current verification scope](LATEST_MANUSCRIPT.md) for the relation to the paper. A [Chinese reference copy](UPSTREAM.zh-CN.md) is also available.

## The original eleven inputs

| Lean input | Source and version used |
|---|---|
| `StandardPoissonTwo` | Cohn–Elkies [1], §2, equation (2.1), Definition 2.2 and the subsequent discussion, p. 693. The input is Poisson summation for complex Schwartz functions on the two-dimensional integer lattice, including translations and absolute convergence. Reversing the frequency gives the project's Fourier convention with a negative exponent. The relevant pages of Stein–Weiss were not independently checked and are not used as the checked source for this input. |
| `DirichletMeanSquareInput` | Baier–Zhao [2], Lemma 6 with $r=2$: the sum of critical-line second moments over all characters modulo $q$, including the principal character, is $\ll_\varepsilon(qT)^{1+\varepsilon}$, in the range $q,T\ge1$ used here. The underlying reference is Montgomery [3], Theorem 10.1, p. 75, equations (10.1)–(10.2), for the primitive fourth moment, together with Ingham's fourth moment of the zeta function recorded on p. 74. The passage to all characters and the endpoint adjustments remain part of the classical input. The project proves the adaptations involving fibers of the cubic character map and the actual moments. |
| `GallagherHybridLargeSieveInput` | Gallagher [4], Theorem 3, equation (15), p. 332. For a common sequence of complex coefficients, the sum over primitive characters of the integral over $-T\le t\le T$ is bounded by an absolute constant times $\sum_n(Q^2T+n)\lvert a_n\rvert^2$. The source assumes $T>1$; the case $T=1$ follows by enlarging the interval of integration to $[-2,2]$. |
| `GallagherOrdinaryLargeSieveInput` | Gallagher [4], Lemma 3, equation (14), p. 332. The ordinary large sieve for a common sequence of complex coefficients on $y<n\le y+z$ has upper bound an absolute constant times $(Q^2+z)\sum_n\lvert a_n\rvert^2$. The project's extra periods, conductor fibers, treatment of imprimitive characters, and joint blocks are proved within the project. |
| `PrimeCubicHasseInput` | Silverman [5], second edition, V.1, Theorem 1.1, p. 138. For a nonsingular short equation and $p>3$, $\lvert p+1-\#E(\mathbb F_p)\rvert\le2\sqrt p$, with the normalization $\lambda_E(p)=a_p/\sqrt p$. Singular local models and the actual coefficients at 2 and 3 are handled within the project. |
| `EllipticArithmeticConductorInput` | Silverman [5], C.16, Proposition 16.2, p. 450, for the Ogg–Saito formula and reduction types, together with Theorem 16.3, p. 451. The input states that the conductor exponent does not exceed the discriminant exponent of the actual minimal model, that the conductor exponent is 1 at multiplicative reduction, and that these data agree with the actual functional equation. This interface combines classical results and standard consequences. Divisibility by the discriminant of the given integral model, $N_E\le32h(E)$, and the counting tail estimates are proved in the project. The wild ramification terms at 2 and 3 are retained. |
| `EllipticAsymmetricAFEInput` | Young [6], §1.2, equation (1), with $G=1$. For every $T>0$, the input is $L(1/2,E)=S_T+\epsilon_E S_{N_E/T}$, where $S_T=\sum_{n\ge1}\lambda_E(n)n^{-1/2}e^{-2\pi n/T}$. This is the asymmetric functional equation identity with an exponential weight. It does not use the GRH hypotheses attached to other results in that paper. |
| `EllipticFunctionalEquationInput` | Breuil–Conrad–Diamond–Taylor [7], Theorem A; Silverman [5], C.16, Theorems 16.3–16.4, p. 451. The input supplies entire continuation, conductor, root number, and functional equation for the actual elliptic curve Euler $L$-function. The normalization is $L_{\mathrm{an}}(s)=L_{\mathrm{ar}}(s+1/2)$, with central point $1/2$. Compatibility between the modular form level and the usual arithmetic conductor is included in the classical interface. |
| `EllipticPrimeQuadraticTwistInput` | Young [8], §14; Silverman [5], C.16, pp. 449–451; Heath-Brown [9], equation (1.1). For a primitive nonsingular short model and a positive prime $d\equiv1\pmod{24}$ with $d\nmid\Delta_E$, the twist is $(d^2a,d^3b)$, its coefficients are multiplied by the quadratic character, its conductor is $N_Ed^2$, and its root number is $\epsilon_E\chi_d(-N_E)$. Compatibility of the Euler factors at every coefficient index remains a classical adaptation. The checked locations in Young and Heath-Brown are preprint pp. 46–47 and preprint p. 2, respectively; these are not journal page numbers. |
| `EllipticCentralNonnegativityInput` | Baruch–Mao [10], Theorem 4.1, equation (4.1), p. 347; §2.1.1, Lemma 2.2 and equation (2.7), pp. 342–343. The input uses the standard specialization giving nonnegativity of the actual elliptic curve central value. The source requires a cuspidal representation with trivial central character, and its formula is applied when $L(\pi,1/2)\ne0$. The specialization requires checking positivity of the local factors and treating zero central values separately. Nonnegativity follows from this specialization; the source does not state it verbatim for arbitrary formal models. |
| `FixedModTwentyFourPNTInput` | Montgomery [3], Chapter 15, Theorem 15.1, equation (15.4), p. 134; the error term is defined on p. 133. The unconditional Bombieri–Vinogradov theorem, specialized to the fixed modulus 24, followed by removal of prime powers and partial summation, gives $\pi_{24}(x)\log x/x\to1/8$. This standard adaptation remains part of the input. The project derives the prime count in $(D,2D]$ and the thresholds for its actual parameter choices. |

## Five additional general inputs

| Lean input | Source and version used |
|---|---|
| `ClassicalMertensProductInput` | Mertens [11], the prime product formula. The required version is the existence of an absolute $C>0$ such that $\prod_{p\le x}p/(p-1)\le C\log x$ for every $x\ge2$. This follows from the asymptotic formula and an increase of the constant on a bounded interval. Local averages, Chinese remainder factorization, and parameter allocation for the paper are proved separately. |
| `ClassicalGammaVerticalLogInput` | NIST DLMF [12], the pole of the Gamma function at the origin, recurrence formula 5.5.1, and vertical Stirling formula 5.11.9. The required general consequence is $\int_{\mathbb R}\lvert\Gamma(\sigma+it)\rvert\,dt\le C(1+\log(1/\sigma))$ for $0<\sigma\le1$. DLMF does not state this integral bound verbatim; the adaptation is given below. |
| `LogDivisorMeanInput` | Tao [13], §3, equations (38), (39), (46), and (51). The five versions for finite sets, squarefree tails, and cubic arguments are stated below. The source is a set of course notes, not a monograph or research article. The ordinary divisor estimates and general Abel summation adaptations remain inputs; the norm equations and actual conductor tail are proved in Lean. |
| `ClassicalPrimeProductMeanInput` | Apostol [14], Chapters 2–3, the framework of convolution and mean values. For $0\le a(p)\le A p^{-\delta}$ with $\delta>0$, the input is $\sum_{n\le W}\prod_{p\mid n}(1+a(p))\ll_{a,A,\delta}W$, including the version for arbitrary finite subsets. This is a general consequence of the standard framework. Its expansion is given below; the book is not claimed to state the same interface verbatim. |
| `ClassicalPositiveAbelTailInput` | Apostol [14], Chapter 3, partial summation. A nonnegative sequence with a linear summatory bound satisfies $\sum_{n>W}f(n)n^{-s}\ll_s W^{1-s}$ for every $s>1$, also for any finite subset of the tail. The constant may also depend on the constant in the original linear bound; it is uniform in $W\ge1$ and the finite tail subset. |

For the Gamma integral, use the recurrence
$\Gamma(\sigma+it)=\Gamma(1+\sigma+it)/(\sigma+it)$ when $|t|\le1$. The numerator is bounded on the relevant compact set, and integration of $(\sigma^2+t^2)^{-1/2}$ gives $1+\log(1/\sigma)$. For $|t|\ge1$, vertical Stirling decay, uniform with the real part in a compact interval, gives a bounded integral. The project proves the Cauchy and Mellin integral adaptations for the actual model family.

The five fields of `LogDivisorMeanInput` are as follows.

| Field | General version used |
|---|---|
| `squarefree_sum` | For $Z\ge1$ and any finite set $R$ of squarefree positive integers in $[1,Z]$, $\sum_{r\in R}\tau(r)^2\ll Z(1+\log Z)^3$. |
| `squarefree_tail` | For $T\ge1$ and any finite set $R$ of squarefree integers in $(T,\infty)$, $\sum_{r\in R}\tau(r)^2/r^2\ll T^{-1}(1+\log T)^3$. |
| `cube_sum` | For a fixed positive integer $q$, $A\ge1$, and any finite $S\subset\{a\in\mathbb Z:0<\lvert a\rvert\le A\}$, $\sum_{a\in S}\tau(q\lvert a\rvert^3)\ll_q A(1+\log A)^3$. |
| `divisor_sum` | For $T\ge1$ and any finite set $R$ of positive integers in $[1,T]$, $\sum_{r\in R}\tau(r)\ll T(1+\log T)$. |
| `divisor_harmonic` | For the same $R,T$, $\sum_{r\in R}\tau(r)/r\ll(1+\log T)^2$. |

The first two follow from $\sum_{n\le x}\tau(n)^2\ll x\log^3x$, nonnegativity, and Abel summation. The third uses $\tau(qn^3)\le\tau(q)\tau(n^3)\le\tau(q)\tau(n)^2$, whose local inequality is $3e+1\le(e+1)^2$. The final two follow from the ordinary divisor mean and partial summation. Increasing the constants covers bounded parameter ranges. The five fields are not asserted to be logically independent.

For the prime product mean, let $g(d)=\prod_{p\mid d}a(p)$ when $d$ is squarefree and $g(d)=0$ otherwise. If $f(n)=\prod_{p\mid n}(1+a(p))$, then $f=1*g$, and hence

$$
\sum_{n\le W}f(n)
\le W\sum_{d\ge1}\frac{g(d)}d
=W\prod_p\left(1+\frac{a(p)}p\right)
\ll_{a,A,\delta}W.
$$

The last step uses $\sum_{n\ge2}A/n^{1+\delta}<\infty$. For the Abel tail bound, if $F(t)=\sum_{1\le n\le t}f(n)\le Ct$, then for $s>1$ and $W\ge1$,

$$
\sum_{n>W}\frac{f(n)}{n^s}
\le sC\int_W^\infty t^{-s}\,dt
=\frac{sC}{s-1}W^{1-s}.
$$

The Lean input is stated for arbitrary finite tail subsets, so convergence of subsequent infinite sums must still be derived. These general arguments document the adaptations included in the classical inputs. The project proves that its specific deletion weight satisfies the required hypotheses and connects that weight to the model coefficients.

## Classical identification for the general deletion supplement

The supplementary module `RevisionGeneralDeletion` also uses
`EllipticGoodReductionConductorInput`: for an actual rational elliptic curve and any prime $p$,

$$
E\text{ has good reduction at }p\quad\Longleftrightarrow\quad p\nmid N_E.
$$

The source is Silverman [5], Appendix C, §16, pp. 450–451. The conductor exponents at good, multiplicative, and additive reduction are respectively $0,1,2+\delta_p$; the wild ramification terms at 2 and 3 are retained. Theorem C.16.3 gives the functional equation with this same arithmetic conductor. This classical identification is not reproved in the project. Its complete Lean type is printed in the [supplementary declaration output](../revision_20261222/latest_revision/verification_runs/latest-main-001/endpoints.log).

This input only rewrites the good reduction indicator in the actual local polynomial as the paper's $\mathbf1_{p\nmid N_E}$. The deletion coefficient estimates for arbitrary $v$ follow from the actual local coefficients, the Hasse input already listed, and finite product arguments; those estimates do not depend on this identification. The original unconditional main theorem still has the 16 inputs above. The supplementary identification is not an additional hypothesis of that theorem.

## Additional conditions for the BSD/PPVW application

BSD is not among the main theorem's 16 inputs. The application also uses the family count in Brumer [15], Lemma 4.3, p. 455; primitivity is defined in equation (1.2), p. 446, and the height box is discussed on pp. 454–455. The family and height are checked against PPVW [16], §5.1, equation (5.1.1). Lean takes only the two-sided order $\#\mathcal E(X)\asymp X^{5/6}$ needed for the application. The precise leading term and error term are not claimed as project proofs.

`ExternalShaFamily` supplies an external family of abelian groups. The proposition `BSD : Prop`, a proof of that proposition, finiteness of those groups under BSD, and the corresponding instance of PPVW Theorem 6.4.2(c) all remain explicit. PPVW (c) also uses its Conjecture 6.3.2; the project supplies this average central value condition from the first moment theorem and the family count. The application uses part (c), not part (b) with its additional conditions.

The external groups have not been constructed and identified in Lean with the actual elliptic Tate–Shafarevich groups, nor has the external BSD proposition been identified with the full BSD conjecture. The checked result is the conditional application to the supplied external objects, with these identification issues left open. **All remarks in the paper are excluded from the formal certification targets; no verification of remarks is claimed.** No new RH or BSD claims are used to replace the independent upper and lower bound proofs.

## References

1. H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. (2) **157** (2003), no. 2, 689–714. [Journal article](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p09.pdf).
2. S. Baier and L. Zhao, *On the low-lying zeros of Hasse–Weil L-functions for elliptic curves*, Adv. Math. **219** (2008), no. 3, 952–985.
3. H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics **227**, Springer, 1971.
4. P. X. Gallagher, *A large sieve density estimate near σ=1*, Invent. Math. **11** (1970), 329–339.
5. J. H. Silverman, *The Arithmetic of Elliptic Curves*, second edition, Graduate Texts in Mathematics **106**, Springer, Dordrecht, 2009. All page references here are to the printed pages of the second edition.
6. M. P. Young, *On the non-vanishing of elliptic curve L-functions at the central point*, Proc. London Math. Soc. (3) **93** (2006), no. 1, 1–42.
7. C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over Q: wild 3-adic exercises*, J. Amer. Math. Soc. **14** (2001), no. 4, 843–939.
8. M. P. Young, *Low-lying zeros of families of elliptic curves*, J. Amer. Math. Soc. **19** (2006), no. 1, 205–250.
9. D. R. Heath-Brown, *The average analytic rank of elliptic curves*, Duke Math. J. **122** (2004), no. 3, 591–623.
10. E. M. Baruch and Z. Mao, *Central value of automorphic L-functions*, Geom. Funct. Anal. **17** (2007), no. 2, 333–384.
11. F. Mertens, *Ein Beitrag zur analytischen Zahlentheorie*, J. Reine Angew. Math. **78** (1874), 46–62.
12. NIST, *Digital Library of Mathematical Functions*, [§5.2](https://dlmf.nist.gov/5.2), [equation 5.5.1](https://dlmf.nist.gov/5.5.E1), [equation 5.11.9](https://dlmf.nist.gov/5.11.E9).
13. T. Tao, *254A, Notes 1: Elementary multiplicative number theory*, 23 November 2014, §3. [Course notes](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/).
14. T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Chapters 2–3.
15. A. Brumer, *The average rank of elliptic curves. I*, Invent. Math. **109** (1992), 445–472.
16. J. Park, B. Poonen, J. Voight and M. M. Wood, *A heuristic for boundedness of ranks of elliptic curves*, J. Eur. Math. Soc. **21** (2019), no. 9, 2859–2903.
