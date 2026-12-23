import EideticConstruction
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Module.HahnBanach

/- The Banach-space formulations of Conjectures 17 and 18 in §6 of
   Abramovich, Aliprantis, Sirotkin and Troitsky. -/
set_option autoImplicit false
noncomputable section
open ContinuousLinearMapWOT

namespace Closability

section General
variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The diagonal action preserves the graph, including the domain condition. -/
def ClosureProperty (U : Subalgebra 𝕜 (X →WOT[𝕜] X)) : Prop :=
  ∀ f : X →ₗ.[𝕜] X,
    (∀ T ∈ U, ∀ x y : X, (x, y) ∈ f.graph → (T x, T y) ∈ f.graph) → f.IsClosable

theorem regular (M : X → X →L[𝕜] X)
    (comm : ∀ x y, M x y = M y x)
    (inj : ∀ x, x ≠ 0 → Function.Injective (M x))
    (U : Subalgebra 𝕜 (X →WOT[𝕜] X))
    (inc : ∀ x, ofCLM (M x) ∈ U) : ClosureProperty U := by
  intro f hf
  have bal (u v x y : X) (hu : (u,v) ∈ f.graph) (hx : (x,y) ∈ f.graph) :
      M u y = M v x := by
    have a : (M u x, M u y) ∈ f.graph := hf _ (inc u) x y hx
    have b : (M x u, M x v) ∈ f.graph := hf _ (inc x) u v hu
    rw [comm x u, comm x v] at b
    exact sub_eq_zero.mp (f.graph_fst_eq_zero_snd (f.graph.sub_mem a b) (sub_self _))
  use f.graph.topologicalClosure.toLinearPMap
  rw [Submodule.toLinearPMap_graph_eq]
  rintro ⟨x,y⟩ hxy (hx : x = 0)
  subst x
  change (0,y) ∈ (f.graph.topologicalClosure : Set (X × X)) at hxy
  rw [Submodule.topologicalClosure_coe] at hxy
  by_cases nz : ∃ u v : X, (u,v) ∈ f.graph ∧ u ≠ 0
  · obtain ⟨u,v,h,ne⟩ := nz
    have sub : (f.graph : Set (X × X)) ⊆ {p | M u p.2 = M v p.1} :=
      fun ⟨x,z⟩ h' => bal u v x z h h'
    have eq : M u y = M v 0 := closure_minimal sub
      (isClosed_eq ((M u).continuous.comp continuous_snd)
        ((M v).continuous.comp continuous_fst)) hxy
    apply inj u ne
    exact eq.trans ((map_zero (M v)).trans (map_zero (M u)).symm)
  · have sub : (f.graph : Set (X × X)) ⊆ {(0,0)} := by
      rintro ⟨u,v⟩ h
      have hu : u = 0 := by_contra fun hu => nz ⟨u,v,h,hu⟩
      exact Prod.ext hu (f.graph_fst_eq_zero_snd h hu)
    have eq : ((0 : X),y) = (0,0) := closure_minimal sub isClosed_singleton hxy
    exact congrArg Prod.snd eq

theorem noncomm (inf : ¬ FiniteDimensional 𝕜 X)
    (h : ∀ S T : X →WOT[𝕜] X, S * T = T * S) : False := by
  have : Nontrivial X := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    exact inf (FiniteDimensional.of_surjective (0 : 𝕜 →ₗ[𝕜] X)
      (fun _ => ⟨0, Subsingleton.elim _ _⟩))
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨f, _, hfx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
  have ne : f x ≠ 0 := by
    rw [hfx]
    exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  let e := (LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜).smulRight x
  apply inf
  apply FiniteDimensional.of_surjective e
  intro y
  have eq := congrArg (fun S : X →WOT[𝕜] X => S x)
    (h (ofCLM (f.smulRight x)) (ofCLM (f.smulRight y)))
  change f (f x • y) • x = f (f x • x) • y at eq
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at eq
  refine ⟨(f x * f x)⁻¹ * (f x * f y), ?_⟩
  change ((f x * f x)⁻¹ * (f x * f y)) • x = y
  rw [mul_smul, eq, inv_smul_smul₀ (mul_ne_zero ne ne)]

/-- One unital algebra. Closedness and failure of density use Mathlib's WOT. -/
def Witness (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ U : Subalgebra 𝕜 (X →WOT[𝕜] X),
    IsClosed (U : Set (X →WOT[𝕜] X)) ∧ ¬ Dense (U : Set (X →WOT[𝕜] X)) ∧
    (∀ x : X, x ≠ 0 → DenseRange (fun S : U => S.val x)) ∧
    (∀ S ∈ U, ∀ T ∈ U, S * T = T * S) ∧ ClosureProperty U

theorem centralizer_example (M : X → X →L[𝕜] X)
    (inf : ¬ FiniteDimensional 𝕜 X)
    (comm : ∀ x y, M x y = M y x)
    (assoc : ∀ x y z, M (M x y) z = M x (M y z))
    (den : ∀ x, x ≠ 0 → DenseRange (M x))
    (inj : ∀ x, x ≠ 0 → Function.Injective (M x)) :
    Witness 𝕜 X := by
  let F : X → (X →WOT[𝕜] X) := fun x => ofCLM (M x)
  let U := Subalgebra.centralizer 𝕜 (Set.range F)
  have inc (x : X) : F x ∈ U := by
    apply (Subalgebra.mem_centralizer_iff 𝕜).mpr
    rintro _ ⟨y,rfl⟩
    apply ContinuousLinearMapWOT.ext
    intro z
    change M y (M x z) = M x (M y z)
    rw [← assoc, comm y x, assoc]
  have lin (S : X →WOT[𝕜] X) (hs : S ∈ U) (x y : X) :
      S (M x y) = M x (S y) :=
    congrArg (fun Q : X →WOT[𝕜] X => Q y)
      (((Subalgebra.mem_centralizer_iff 𝕜).mp hs (F x) (Set.mem_range_self x)).symm)
  have abel (S : X →WOT[𝕜] X) (hs : S ∈ U) (T : X →WOT[𝕜] X) (ht : T ∈ U) :
      S * T = T * S := by
    apply ContinuousLinearMapWOT.ext
    intro z
    change S (T z) = T (S z)
    by_cases hz : z = 0
    · simp [hz]
    refine (den z hz).induction_on (p := fun u => S (T u) = T (S u)) z
      (isClosed_eq (S.toCLM.continuous.comp T.toCLM.continuous)
        (T.toCLM.continuous.comp S.toCLM.continuous)) ?_
    intro w
    rw [lin T ht, comm z (T w), lin S hs, comm (T w) (S z), ← lin T ht,
      comm (S z) w, ← lin S hs, comm w z]
  have closed : IsClosed (U : Set (X →WOT[𝕜] X)) := Set.isClosed_centralizer _
  refine ⟨U,closed,?_,?_,abel,regular M comm inj U inc⟩
  · intro hd
    have full (S : X →WOT[𝕜] X) : S ∈ U := by
      show S ∈ (U : Set (X →WOT[𝕜] X))
      rw [← closed.closure_eq, dense_iff_closure_eq.mp hd]
      trivial
    exact noncomm inf (fun S T => abel S (full S) T (full T))
  · intro x hx y
    apply closure_mono _ (den x hx y)
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨F z, inc z⟩, comm z x⟩

end General

open EideticIdeal TopologicalSpace

theorem tower_separable (T : Tower) : SeparableSpace T.X := by
  have dense : Dense (⋃ n, Set.range (T.incl n)) := by
    intro x
    exact mem_closure_of_tendsto (T.approximate x)
      (Filter.Eventually.of_forall fun n => Set.mem_iUnion.mpr ⟨n, _, rfl⟩)
  apply dense.isSeparable_iff.mp
  exact isSeparable_iUnion.mpr fun n =>
    isSeparable_range (T.incl n).continuous_of_finiteDimensional

/-- Use the actual tower from the 13 December construction, retaining separability. -/
theorem example_exists :
    ∃ (X : Type) (_g : NormedAddCommGroup X) (_s : NormedSpace ℂ X),
      CompleteSpace X ∧ SeparableSpace X ∧ ¬ FiniteDimensional ℂ X ∧ Witness ℂ X := by
  let T := Packet.supply.build
  have H := T.frame.transitive
  exact ⟨T.X, inferInstance, inferInstance, inferInstance, tower_separable T, T.frame.infinite,
    centralizer_example (fun x => T.frame.μ x) T.frame.infinite H.comm H.assoc H.dense
      (fun _ hx => H.injective hx)⟩

theorem real_example_exists :
    ∃ (X : Type) (_g : NormedAddCommGroup X) (_s : NormedSpace ℝ X),
      CompleteSpace X ∧ SeparableSpace X ∧ ¬ FiniteDimensional ℝ X ∧ Witness ℝ X := by
  let T := Packet.supply.build
  have H := T.frame.transitive
  let _ := NormedSpace.restrictScalars ℝ ℂ T.X
  have inf : ¬ FiniteDimensional ℝ T.X :=
    fun _ => T.frame.infinite (Module.Finite.of_restrictScalars_finite ℝ ℂ T.X)
  exact ⟨T.X, inferInstance, inferInstance, inferInstance, tower_separable T, inf,
    centralizer_example (fun x => (T.frame.μ x).restrictScalars ℝ) inf H.comm H.assoc H.dense
      (fun _ hx => H.injective hx)⟩

end Closability
#print axioms Closability.example_exists
#print axioms Closability.real_example_exists
