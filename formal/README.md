# Lean proof sources: radical product, inaccessible prime, and Closure Property

Lean 4.36.0, Mathlib v4.36.0.

The 17 modules are the original product development and subsequent application proofs. Every SHA-256 matches the 21 December recorded successful `lean` and `leanchecker` replay. See [recorded-replay.tsv](recorded-replay.tsv) and [recorded-axioms.txt](recorded-axioms.txt). These are selected evidence from that run, not a new run in this repository.

Endpoints:

- `EideticIdeal.exists_transitive_product` — unconditional existence of a complete infinite-dimensional normed space with the commutative associative continuous product, injective dense-range multiplication, closed-ideal assertion and no nonzero continuous multiplicative functional.
- `EideticIdeal.exists_radical_simple` — nonunital commutative normed ring formulation, complete and infinite-dimensional, with closed ideal and quasispectral conclusions.
- `ClosedPrime.exists_counterexample`, `ClosedPrime.exists_with_multiples`, `ClosedPrime.exists_missed_chain` — closed nonmaximal prime in a Banach domain, common multiples, and a chain failing the claimed Case III intersection step.
- `Closability.example_exists`, `Closability.real_example_exists` — proper WOT-closed transitive commutative operator algebra with the Closure Property on a complete separable infinite-dimensional Banach space over each field. These types do not assert a Hilbert-space norm.

The formal package does **not** certify the identification with $c_0$, monogenicity, the complete nuclear Fréchet example, or the five research manuscripts as wholes. The scope of Paper 27's conditional Fréchet statements is separate.

For a clean local check, install Lean 4.36 via elan and obtain Mathlib v4.36.0. A minimal pinned dependency configuration is supplied. `lake update` and `lake exe cache get` prepare the dependencies; `lake build` targets the modules in this package, with `Audit.lean` printing their foundational axioms. Alternatively compile the modules in the order of recorded-replay.tsv in a shared Lean 4.36/Mathlib v4.36 project, checking each generated olean with leanchecker. The minimal Lake configuration was assembled for this draft and has not been cold-fetched or built here.
