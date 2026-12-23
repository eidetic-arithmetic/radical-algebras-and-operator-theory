# Consequences and proof boundaries of the radical product

**Research note accompanying the December 2026 drafts.** These statements derive from the original 13 December product construction and a separate 21 December review/formalization. The externally cited questions are distinguished from claims of priority. Jason Gray's Eidetics research; AI-assisted mathematical review.

## Inaccessible closed prime

The Lean theorem [`EideticIdeal.exists_radical_simple`](formal/EideticRadical.lean) supplies a complete infinite-dimensional nonunital commutative complex normed algebra $A$, with injective dense-range multiplication by each nonzero element, only trivial closed two-sided ideals, and quasispectrum $\{0\}$.

Let $B=\mathbb C1\oplus A$ be its sum-norm unitization. Every element with nonzero scalar part is invertible (quasispectrum criterion). Products of nonzero elements of $A$ are nonzero by the injective multiplication property. Hence $B$ is an infinite-dimensional Banach integral domain. The scalar kernel $A$ is a closed maximal ideal and is nonzero. A proper ideal of $B$ lies in $A$. If a closed ideal contains $0\ne b\in A$, it contains $bA$, whose closure is $A$. Thus the only closed ideals are $0,A,B$. Zero is prime, closed and nonmaximal, but the intersection of strictly larger closed ideals is $A$, not zero.

This contradicts the accessibility assertion in Garimella [arXiv:2505.04849v1, Theorems 3.1–3.2](https://arxiv.org/abs/2505.04849v1). Runde's earlier conditional equivalences and powers argument should be credited: [Pacific J. Math. 147 (1991), Theorem 5 and the ensuing remark](https://msp.org/pjm/1991/147-2/pjm-v147-n2-p12-p.pdf). No result about a discontinuous derivation or epimorphism follows from accessibility failure alone.

For the distinct chain question, a countable family of nonzero multipliers has a dense set of common multiples: construct an inverse sequence along the dense multiplier maps, making the errors in each earlier coordinate summable; completeness gives coherent limits. Consequently every countable collection of nonzero ideals of $B$ intersects nontrivially. For a nonzero prime $P$ and $0\ne v\in P$, choose $0\ne w\in \bigcap_{n\ge1}v^nA$. The ideal $wB$ does not meet the multiplicative set $\{sv^j:s\notin P, j\ge0\}$: otherwise cancellation gives $s\in vB\subset P$. The prime ideal theorem produces a nonzero prime below $P$ missing $v$. A maximal chain of primes strictly between zero and $A$ therefore intersects in zero (a nonzero intersection would itself be a prime and admit a further strict nonzero descent). No countable subfamily is coinitial. This is the obstruction to Case III's claimed Zorn step: a chain of nonclosed primes can have closed intersection zero.

Lean proofs: [ClosedPrime.lean](formal/ClosedPrime.lean), [DenseThreads.lean](formal/DenseThreads.lean), [PrimeChains.lean](formal/PrimeChains.lean). The exact endpoints include the algebra/domain assumptions, closedness and primality of zero, nonmaximality, and the missed-chain conclusion. The recorded replay used only the standard axioms.

## AAST Closure Property: real and complex Banach-space counterexamples

Abramovich, Aliprantis, Sirotkin and Troitsky, [Positivity 9 (2005), 273–286](https://doi.org/10.1007/s11117-004-3786-9), §§5–6, formulate conjectures about transitive operator algebras with the Closure Property. The relevant Banach-space formulations (Conjectures 17 and 18) predict WOT density or exclude commutative examples. Here the Closure Property quantifies over **every** linear partial map with invariant domain and invariant graph for the diagonal action. It asks that the closure of the graph be a graph.

Take $X$ to be a complete commutative associative multiplication space from the radical construction, and set
$$
\mathcal U=\{M_x:x\in X\}',\qquad M_x(y)=xy.
$$
For the real case use the underlying real Banach space, with all commutants taken over $\mathbb R$. The algebra is unital and WOT closed; it contains all $M_x$ and is transitive since multiplication by each nonzero element has dense range. If $S,T\in\mathcal U$, then
$$
ST(xy)=S(x)T(y)=TS(xy).
$$
Products are dense, so the commutant is commutative. It is proper because the full bounded-operator algebra in infinite dimension contains noncommuting rank-one maps.

If $F:Y\to X$ is a linear map on an invariant domain and its graph is invariant, choose $0\ne u\in Y$ (the zero domain is immediate). For every $x\in Y$,
$$
 M_uF(x)=F(ux)=M_xF(u)=M_{F(u)}x.
$$
This closed linear constraint contains the graph, and its intersection with $\{0\}\times X$ is zero by injectivity of $M_u$. Hence $F$ is closable. No bounded approximate identity is necessary. This argument applies to every algebra containing the regular multiplication action. The rational strict cyclicity and confluence mechanism has antecedents in [Bercovici, Douglas, Foiaş and Pearcy, arXiv:0908.0729v2](https://arxiv.org/abs/0908.0729v2), which are not the same as the existence of this Banach multiplication example.

Lean proof: [Closability.example_exists and Closability.real_example_exists](formal/Closability.lean). Its concrete tower proves separability, which the earlier abstract algebra theorem alone did not state. The endpoints use actual weak operator topology and graph invariance. Neither asserts a Hilbert-space norm. The special algebra of polynomials in one operator need not inherit closure from its commutant.

## AAST first failure of transitivity: real-field review extension

The original [One operator for the whole list](Eidetics-One-Operator-for-the-Whole-List.pdf) proves, in its stated complex Hilbert-space setting, a first failure at every length $m\ge2$, via the prescribed rank monoid $m\mathbb N_0$. This addresses the substance of AAST Conjecture 14 for $m\ge3$; their standing scalar convention was real.

The separate 21 December review extends the construction over real Hilbert spaces: start with real orthogonal lines for the requested tuples, use nonvanishing real polynomials over the infinite field, transpose for tuple factorizations, real quotient norms and filtrations, real diagonal embeddings and both real linear corrections. Real singular-value decomposition and Cauchy–Schwarz give the same bounds; take signs rather than complex phases for trace separation. Real WOT tests are finite vector-functional sums. Thus the proposed rank realization extends by running the construction over $\mathbb R$, **not** by restricting a complex algebra to real scalars, which would introduce multiplication by $i$ in the commutant and obstruct two-transitivity. This is written review evidence, not a Lean theorem or external referee certification. The trace criterion and earlier separation/propagation ideas are credited in the original manuscript.

## Why the long Banach proof is the source

The condensed Paper 27 proof from 18 December was reviewed on 21 December and should not be used as a standalone certification. Three issues were identified:

1. Adjacent thread errors tending to zero plus equality of the supremum and limiting norms do not define a vector space. Opposite tails with matching initial spikes give a counterexample to additive closure. Use the closure of the increasing union of finite-stage images with exact projection equations, as in the long manuscript's [completion](edition/sections/simple_space.tex).
2. A detector stage cannot be fixed for the source before its target and then supply all unit-ball targets through a fixed finite-dimensional image. Instead choose a stage for source detection and target approximation, obtain the finite correction and its cost, then choose the later stage far enough to control the input approximation times that cost. The [formal residual estimate](formal/EideticDetection.lean) has that order of quantifiers.
3. Dense range does not require convergence of the inverse approximations. Only the images converge. Convergent inverse approximations for every target would imply, for example, $a=aw$ for nonzero $a$, contradicting invertibility of $1-w$ in the unitization. The [range proof](formal/EideticRange.lean) iterates a residual contraction, obtaining for each epsilon a finite multiplier, without claiming a bounded inverse.

The long manuscript and the formal product proof contain the required construction; the flawed condensed edition is deliberately not released here. For the exact closed ideal question cite Illoussamen and Runde (1999), [Bull. Austral. Math. Soc.](https://doi.org/10.1017/S0004972700033414), pp. 153–154. For the incomplete topological subalgebra precedents distinguish Read, [Studia Math. 171 (2005), 295–303](https://doi.org/10.4064/sm171-3-6), and Żelazko, [Colloq. Math. 74 (1997), 239–242](https://matwbn.icm.edu.pl/ksiazki/cm/cm74/cm7427.pdf). The former formal existence theorem checks neither isomorphism to $c_0$ nor existence of a single topological generator. The Fréchet construction remains a written result; the stronger Banach subalgebra generation problem is open.
