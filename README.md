# Radical algebras and operator dynamics

**Research drafts for review — December 2026.** A consolidated collection of five continuations of Jason Gray's *Eidetics*, with their original OpenAI Codex credit and review labels preserved. This collection makes the source proofs behind several of the algebraic engines invoked in Paper 35 available separately. No claim of independent human referee review or new priority is made.

## Reading guide

| Manuscript | Main claim and boundary |
|---|---|
| [A commutative topologically simple radical Banach algebra](Eidetics-A-Commutative-Topologically-Simple-Radical-Banach-Algebra.pdf) · [source](edition/simple.tex) | Theorem 1.1: a complex Banach algebra isomorphic as a space to $c_0$, with a topological generator and injective dense-range multiplication by every nonzero element. This implies topological simplicity, radicality, and a multiplication operator with no nontrivial closed invariant subspace. The same volume gives further generator obstructions and a complete nuclear Fréchet algebra; the stronger Banach problem asking every nonzero element to generate by powers remains open. |
| [When one trial recovers the commutant](Eidetics-When-One-Trial-Recovers-the-Commutant.pdf) · [source](edition/trials.tex) | A proposed Hilbert-space operator with every nonzero vector hypercyclic for the operator and adjoint, simultaneous late-power recovery of commuting targets in strong-star topology, and an example with no cyclic pair even for the whole diagonal commutant (Theorem 8.1). This last assertion is stronger than having a single dense orbit without a cyclic double; it needs specialist review. |
| [One operator for the whole list](Eidetics-One-Operator-for-the-Whole-List.pdf) · [source](edition/operator.tex) | First failure of simultaneous transitivity at every prescribed length, plus the finite-support rank-monoid classification. Complex Hilbert-space proof; a real-field review extension is distinguished in [the consequence note](CONSEQUENCES.md). |
| [A free algebra in the commutant](Eidetics-A-Free-Algebra-in-the-Commutant.pdf) · [source](edition/free.tex) | A transitive quasinilpotent Hilbert-space operator whose whole commutant admits the free analytic Toeplitz algebra as a normal completely isometric retract. Noncommutative quotient, center, centralizer and two-copy representation results. A later independent AI-assisted mathematical audit found no fatal gap; finite checks are not proof of the limit. |
| [Two questions on rank-one perturbations](Eidetics-Two-Questions-on-Rank-One-Perturbations.pdf) · [source](edition/moments.tex) | Responses to Tcaciuc's questions and an exact proposed realization theorem for every nonpolynomial entire scalar resolvent vanishing at zero under transitivity and quasinilpotence. The finite checks do not establish the limiting theorem. |

## Formal evidence, additional consequences, and corrections

- [Inaccessible closed prime and closure-property counterexamples](CONSEQUENCES.md) explains the separate consequences of the formally checked radical product: construction of a Banach domain with inaccessible nonmaximal zero prime, and real and complex **Banach-space** counterexamples to AAST Conjectures 17 and 18. It does not assert a Hilbert-space norm or produce a discontinuous derivation.
- The [formal package](formal/README.md) includes 17 Lean 4.36/Mathlib v4.36 modules, the selected recorded replay receipts, and axiom statements. Their SHA-256 values match the earlier passed Lean/leanchecker run. No fresh Lean kernel replay was conducted for this publication. The exact formal existence types do **not** include the $c_0$ identification, monogenicity, the nuclear Fréchet construction, or the Hilbert-space operator manuscripts.
- The [review corrections](CONSEQUENCES.md#why-the-long-banach-proof-is-the-source) identify three issues in the condensed Paper 27 proof. This collection intentionally publishes the original longer argument and the formal product proof instead of presenting the flawed condensed account as verified.
- The selected [finite checks](checks/) and [recorded finite outputs](reports/) remain finite arithmetic/linear-algebra evidence, not proofs of transitivity or convergence. Python 3 with SymPy, NumPy and SciPy as appropriate.

## Rebuild

The original LaTeX sources and their selected dependencies are reproduced with their source identity. Bibliographies in `build/*-refs.tex` are generated from the original reference entries for each manuscript (not a full private bibliography). Compile from `edition` with a standard LaTeX distribution containing the required packages. For example:

```sh
cd edition
for p in simple trials operator free moments; do
  for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=../build "$p.tex"
  done
done
```

The archived PDFs are byte-for-byte copies, not newly rebuilt in this release. See `SHA256SUMS` and `SOURCE-BLOBS.tsv` for identities.
