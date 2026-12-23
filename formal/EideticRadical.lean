import EideticConstruction
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# The standard Banach algebra formulation

Use the commutative complex Banach algebra character theorem on the
ℓ¹-unitization. In particular, no regularity of the original norm
for the left regular representation is assumed.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology WeakDual WithLp
namespace EideticIdeal

section Spectrum
variable {A : Type} [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- A classical consequence of the character description of the spectrum. -/
theorem quasi_of_no_character
    (nochar : ∀ f : A →L[ℂ] ℂ, (∀ x y, f (x * y) = f x * f y) → f = 0)
    (a : A) : quasispectrum ℂ a = {0} := by
  let B := WithLp 1 (Unitization ℂ A)
  let e : B ≃ₐ[ℂ] Unitization ℂ A := unitizationAlgEquiv ℂ
  let : NormedCommRing B := NormedCommRing.mk (fun x y => e.injective (by
    rw [map_mul, map_mul, mul_comm]))
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (quasispectrum.zero_mem _ _))
  intro z hz
  rw [Unitization.quasispectrum_eq_spectrum_inr,
    ← AlgEquiv.spectrum_eq e.symm] at hz
  obtain ⟨χ, eq⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  let j : A →L[ℂ] B :=
    { toLinearMap := e.symm.toLinearMap.comp (Unitization.inrHom ℂ ℂ A)
      cont := (unitization_isometry_inr (𝕜 := ℂ) (A := A)).continuous }
  have hj (x y : A) : j (x*y) = j x * j y := by
    change e.symm (↑(x*y) : Unitization ℂ A) = e.symm ↑x * e.symm ↑y
    rw [Unitization.inr_mul, map_mul]
  let f : A →L[ℂ] ℂ :=
    { toFun := fun a => χ (j a)
      map_add' := by intros; simp
      map_smul' := by intros; simp
      cont := (map_continuous χ).comp j.continuous }
  have mul (x y : A) : f (x*y) = f x * f y := by
    change χ (j (x*y)) = χ (j x) * χ (j y)
    rw [hj, map_mul]
  have h0 := nochar f mul
  have h : f a = z := eq
  rw [h0, zero_apply] at h
  exact h.symm

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
theorem rad_of_quasi (zero : ∀ x : A, quasispectrum ℂ x = {0}) (x : A) :
    IsQuasiregular x := by
  have h : ((1 : ℂˣ) : ℂ) ∉ quasispectrum ℂ (-x) := by simp [zero]
  rw [quasispectrum.units_mem_iff] at h
  simpa using h

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
theorem radius_of_quasi {x : A} (h : quasispectrum ℂ x = {0}) : spectralRadius ℂ x = 0 := by
  simp [spectralRadius, h]

end Spectrum



section Ring
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

abbrev normedRingOf (M : X →L[ℂ] X →L[ℂ] X) (h : TransitiveProduct M) :
    NonUnitalNormedCommRing X where
  __ := (inferInstance : NormedAddCommGroup X)
  mul x y := M x y
  mul_assoc := h.assoc
  mul_comm := h.comm
  zero_mul x := by change M 0 x = 0; rw [map_zero, zero_apply]
  mul_zero x := map_zero (M x)
  left_distrib x y z := map_add (M x) y z
  right_distrib x y z := by
    change M (x + y) z = M x z + M y z
    rw [map_add, add_apply]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := ((M x).le_opNorm y).trans (mul_le_mul_of_nonneg_right
    ((M.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h.bounded)) (norm_nonneg _))

end Ring

section Algebra
variable {A : Type} [NonUnitalNormedCommRing A]

theorem trivial_ideal
    (dense : ∀ a : A, a ≠ 0 → DenseRange (fun x : A => a * x))
    (I : TwoSidedIdeal A) (h : IsClosed (I : Set A)) : I = ⊥ ∨ I = ⊤ := by
  by_cases all : ∀ a ∈ I, a = (0 : A)
  · exact Or.inl (eq_bot_iff.mpr (fun a ha => all a ha))
  push Not at all
  obtain ⟨a, ha, nz⟩ := all
  right
  refine eq_top_iff.mpr fun x _ => ?_
  exact (dense a nz).induction_on (p := fun y => y ∈ I) x h (fun z => I.mul_mem_right a z ha)

end Algebra

/-- The closed ideal theorem in terms of Mathlib's own types for algebras,
ideals, quasiregularity, quasispectrum and spectral radius. -/
theorem exists_radical_simple :
    ∃ (A : Type) (_r : NonUnitalNormedCommRing A) (_s : NormedSpace ℂ A)
      (_t : IsScalarTower ℂ A A) (_u : SMulCommClass ℂ A A),
    CompleteSpace A ∧ ¬ FiniteDimensional ℂ A ∧
    (∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) ∧
    (∀ a : A, a ≠ 0 → DenseRange (fun x => a * x)) ∧
    (∀ a : A, a ≠ 0 → Function.Injective (fun x => a * x)) ∧
    (∀ a : A, IsQuasiregular a) ∧
    (∀ a : A, quasispectrum ℂ a = {0}) ∧
    (∀ a : A, spectralRadius ℂ a = 0) := by
  obtain ⟨X, g, s, comp, inf, M, bd, comm, assoc, den, inj, _, nc⟩ :=
    exists_transitive_product
  let r := normedRingOf M ⟨bd, comm, assoc, den⟩
  let t : IsScalarTower ℂ X X := ⟨fun a x y => by
    change M (a • x) y = a • M x y
    rw [map_smul, smul_apply]⟩
  let u : SMulCommClass ℂ X X := ⟨fun a x y => by
    change a • M x y = M x (a • y)
    rw [map_smul]⟩
  have zero := quasi_of_no_character (A := X) nc
  exact ⟨X, r, s, t, u, comp, inf, trivial_ideal den, den, inj,
    rad_of_quasi zero, zero, fun a => radius_of_quasi (zero a)⟩

end EideticIdeal

