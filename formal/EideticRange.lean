import EideticDetection

/-!
# Gathering and distinction

In a commutative associative continuous bilinear product, dense range
at every nonzero vector already implies injectivity there. The same
hypothesis excludes every nontrivial closed stable subset containing
a nonzero vector. No spectral result is used in either implication.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace EideticIdeal

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The properties sought of the product, without reference to a particular presentation. -/
structure TransitiveProduct (M : Y →L[ℂ] Y →L[ℂ] Y) : Prop where
  bounded : ‖M‖ ≤ 1
  comm : ∀ x y, M x y = M y x
  assoc : ∀ x y z, M (M x y) z = M x (M y z)
  dense : ∀ x, x ≠ 0 → DenseRange (M x)

namespace TransitiveProduct
variable {M : Y →L[ℂ] Y →L[ℂ] Y} (H : TransitiveProduct M)
include H

theorem cancel_zero {x y : Y} (hx : x ≠ 0) (eq : M x y = 0) : y = 0 := by
  have ann : ∀ z, M y z = 0 := by
    intro z
    apply (H.dense x hx).induction_on (p := fun t => M y t = 0) z
      (isClosed_eq (M y).continuous continuous_const)
    intro w
    rw [← H.assoc, H.comm y x, eq, map_zero, zero_apply]
  by_contra hy
  exact hx ((H.dense y hy).induction_on (p := fun t => t = 0) x
    (isClosed_eq continuous_id continuous_const) ann)

theorem injective {x : Y} (hx : x ≠ 0) : Function.Injective (M x) := by
  intro a b h
  exact sub_eq_zero.mp (H.cancel_zero hx (by rw [map_sub, h, sub_self]))

theorem whole {A : Set Y} (closed : IsClosed A)
    (stable : ∀ a ∈ A, ∀ z, M a z ∈ A) {x : Y} (hx : x ≠ 0) (mem : x ∈ A) :
    A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  exact (H.dense x hx).induction_on (p := fun t => t ∈ A) y closed (stable x mem)

theorem no_character (inf : ¬ FiniteDimensional ℂ Y)
    (f : Y →L[ℂ] ℂ) (mult : ∀ x y, f (M x y) = f x * f y) : f = 0 := by
  have noninj : ¬ Function.Injective f :=
    fun h => inf (FiniteDimensional.of_injective f.toLinearMap h)
  unfold Function.Injective at noninj
  push Not at noninj
  obtain ⟨a, b, h, ab⟩ := noninj
  have hk : f (a-b) = 0 := by rw [map_sub, h, sub_self]
  ext x
  apply (H.dense (a-b) (sub_ne_zero.mpr ab)).induction_on
    (p := fun t => f t = 0) x (isClosed_eq f.continuous continuous_const)
  intro z
  rw [mult, hk, zero_mul]
end TransitiveProduct

namespace Tower.Frame
variable {T : Tower} (R : T.Frame Y) [CompleteSpace Y]

omit [CompleteSpace Y] in
private theorem normalize {x : Y} (hx : x ≠ 0) :
    ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem improve {x : Y} (hx : x ≠ 0) (y : Y) : ∃ w, ‖y - R.μ x w‖ ≤ 3/4 * ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  let a := (‖x‖ : ℂ)⁻¹
  let c := (‖y‖ : ℂ)
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  obtain ⟨v, hv⟩ := R.residual (smul_ne_zero ha hx) (normalize hx).le (normalize hy).le
  refine ⟨c • a • v, ?_⟩
  have h := mul_le_mul_of_nonneg_left hv (norm_nonneg c)
  rw [← norm_smul, smul_sub, smul_inv_smul₀ hc, map_smul, smul_apply] at h
  rw [norm_sub_rev, map_smul, map_smul, mul_comm (3/4 : ℝ)]
  exact h.trans_eq (by rw [show ‖c‖ = ‖y‖ from Complex.norm_of_nonneg (norm_nonneg y)])

theorem iterate {x : Y} (hx : x ≠ 0) (y : Y) (n : ℕ) :
    ∃ w, ‖y - R.μ x w‖ ≤ (3/4)^n * ‖y‖ := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ := R.improve hx (y - R.μ x w)
    refine ⟨w+v, ?_⟩
    rw [map_add, ← sub_sub, pow_succ', mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem dense {x : Y} (hx : x ≠ 0) : DenseRange (R.μ x) := by
  apply Metric.denseRange_iff.mpr
  intro y ε hε
  have lim : Tendsto (fun n : ℕ => (3/4)^n * ‖y‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖y‖
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨w, hw⟩ := R.iterate hx y n
  exact ⟨w, by rw [dist_eq_norm]; exact lt_of_le_of_lt hw hn⟩

theorem transitive : TransitiveProduct R.μ :=
  ⟨R.contractive, R.comm, R.assoc, fun _ hx => R.dense hx⟩

end Tower.Frame

theorem Tower.realize (T : Tower) :
    ∃ (X : Type) (_g : NormedAddCommGroup X) (_s : NormedSpace ℂ X),
    CompleteSpace X ∧ ¬ FiniteDimensional ℂ X ∧
    ∃ M : X →L[ℂ] X →L[ℂ] X, TransitiveProduct M ∧
      (∀ x, x ≠ 0 → Function.Injective (M x)) ∧
      (∀ A : Set X, IsClosed A → (∀ a ∈ A, ∀ z, M a z ∈ A) →
        ∀ x ∈ A, x ≠ 0 → A = Set.univ) ∧
      (∀ f : X →L[ℂ] ℂ, (∀ x y, f (M x y) = f x * f y) → f = 0) :=
  ⟨T.X, inferInstance, inferInstance, inferInstance, T.frame.infinite,
    T.frame.μ, T.frame.transitive, fun _ hx => T.frame.transitive.injective hx,
    fun _ h s _ m hn => T.frame.transitive.whole h s hn m,
    T.frame.transitive.no_character T.frame.infinite⟩

end EideticIdeal

