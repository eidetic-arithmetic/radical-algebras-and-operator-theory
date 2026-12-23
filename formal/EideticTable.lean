import EideticStage

/-!
# Tables on complex sup spaces

The real structure constants are taken in the normalized coordinate
vectors. Entrywise error estimates below control the complete bilinear
map, including pairs in which neither argument is an old state.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace EideticIdeal

abbrev Table (I : Type) := I → I → I → ℝ

namespace Table
variable {I : Type} [Fintype I]

def eval (a : Table I) (x y : I → ℂ) (k : I) : ℂ :=
  ∑ i, ∑ j, (a i j k : ℂ) * x i * y j

def bil (a : Table I) : (I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.mk₂ ℂ (eval a)
    (by intros; ext k : 1; simp [eval, mul_add, add_mul, sum_add_distrib])
    (by
      intro c x y
      funext k
      simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; ext k : 1; simp [eval, mul_add, sum_add_distrib])
    (by
      intro c x y
      funext k
      simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

def mul (a : Table I) : (I → ℂ) →L[ℂ] (I → ℂ) →L[ℂ] (I → ℂ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (bil a))

theorem mul_apply (a : Table I) (x y : I → ℂ) (k : I) :
    mul a x y k = ∑ i, ∑ j, (a i j k : ℂ) * x i * y j := rfl

theorem error {a b : Table I} {η : ℝ} (hη : 0 ≤ η)
    (small : ∀ i j k, |a i j k - b i j k| ≤ η) (x y : I → ℂ) :
    ‖mul a x y - mul b x y‖ ≤ (Fintype.card I : ℝ)^2 * η * ‖x‖ * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rw [Pi.sub_apply, mul_apply, mul_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, η * ‖x‖ * ‖y‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← sub_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul
        (mul_le_mul (small i j k) (norm_le_pi_norm x i) (norm_nonneg _) hη)
        (norm_le_pi_norm y j) (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

theorem tolerance (I : Type) [Fintype I] {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (a b : Table I), (∀ i j k, |a i j k - b i j k| ≤ η) →
      ∀ x y, ‖mul a x y - mul b x y‖ ≤ δ * ‖x‖ * ‖y‖ := by
  let D := (Fintype.card I : ℝ)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have η : 0 < δ / (D + 1) := by positivity
  refine ⟨_, η, fun a b h x y => (error η.le h x y).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    (norm_nonneg y)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) η.le).trans ?_
  exact le_of_eq (div_mul_cancel₀ _ (by positivity : D + 1 ≠ 0))

@[simp] theorem zero (x y : I → ℂ) : mul (0 : Table I) x y = 0 := by
  funext k
  simp [mul_apply]

end Table
end EideticIdeal

