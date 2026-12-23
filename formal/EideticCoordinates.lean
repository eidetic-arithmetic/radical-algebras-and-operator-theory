import EideticScale

/-!
# Changing coordinates without changing the product

The diagonal map puts a state in both old places, in their respective
normalized coordinates. The second placement uses only the plus slot.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace EideticIdeal.Layout

namespace Weight
variable {D : Layout} (w v : D.Weight)

def changeTo : D.V →ₗ[ℂ] D.V where
  toFun x i := ((v i / w i : ℝ) : ℂ) * x i
  map_add' x y := by funext; simp [mul_add]
  map_smul' c x := by funext; simp [mul_left_comm]

theorem change_apply (x : D.V) (i : D.ι) :
    w.changeTo v x i = ((v i / w i : ℝ) : ℂ) * x i := rfl

theorem faithful {x : D.V} (hx : x ≠ 0) : 0 < ‖w.changeTo v x‖ := by
  apply norm_pos_iff.mpr
  intro eq
  apply hx
  funext i
  have h0 : ((v i / w i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (v.nz i) (w.nz i))
  have h := congrFun eq i
  rw [change_apply, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left h0

theorem half (h : v.Cheaper w) (x : D.V) : ‖w.changeTo v x‖ ≤ ‖x‖ / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [change_apply, norm_mul, Complex.norm_of_nonneg (div_pos (v.pos i) (w.pos i)).le]
  have q : v i / w i ≤ 1/2 := (div_le_iff₀ (w.pos i)).mpr (by linarith [h i])
  exact (mul_le_mul q (norm_le_pi_norm x i) (norm_nonneg _)
    (by norm_num)).trans_eq (by ring)

theorem intertwine (x y : D.V) :
    v.M (w.changeTo v x) (w.changeTo v y) = w.changeTo v (w.M x y) := by
  funext k
  rw [change_apply, formula, formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [change_apply, change_apply]
  by_cases eq : D.deg i + D.deg j = D.deg k
  · simp only [tab, ite_eq_left eq, Complex.ofReal_div, Complex.ofReal_mul]
    have wi := w.cnz i
    have wj := w.cnz j
    have wk := w.cnz k
    have vi := v.cnz i
    have vj := v.cnz j
    field_simp
  · simp [tab, eq]

end Weight

variable (D : Layout)

def pair (x y : D.V) : D.next.V
  | .inl i => x i
  | .inr (.inl j) => y j
  | .inr (.inr _) => 0

@[simp] theorem first (x y : D.V) (i : D.ι) : D.pair x y (D.low i) = x i := rfl
@[simp] theorem second (x y : D.V) (i : D.ι) : D.pair x y (D.high i) = y i := rfl
@[simp] theorem mixed (x y : D.V) (i j : D.ι) : D.pair x y (D.mix i j) = 0 := rfl

theorem pair_sub (x y z h : D.V) :
    D.pair x y - D.pair z h = D.pair (x-z) (y-h) := by
  funext i
  rcases i with i | i | p <;> simp [pair]

def L : D.next.V →L[ℂ] D.V := LinearMap.toContinuousLinearMap
  { toFun := fun x i => x (D.low i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def P : D.next.V →L[ℂ] D.V := LinearMap.toContinuousLinearMap
  { toFun := fun x i => x (D.high i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

@[simp] theorem L_pair (x y : D.V) : D.L (D.pair x y) = x := rfl
@[simp] theorem P_pair (x y : D.V) : D.P (D.pair x y) = y := rfl

theorem L_le (z : D.next.V) : ‖D.L z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z (D.low i)

theorem P_le (z : D.next.V) : ‖D.P z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z (D.high i)

theorem pair_norm (x y : D.V) : ‖D.pair x y‖ = max ‖x‖ ‖y‖ := by
  refine le_antisymm ?_ (max_le (D.L_le (D.pair x y)) (D.P_le (D.pair x y)))
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))).mpr
  rintro (i | j | ⟨i,j⟩)
  · exact le_max_of_le_left (norm_le_pi_norm x i)
  · exact le_max_of_le_right (norm_le_pi_norm y j)
  · change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]
    exact le_max_of_le_left (norm_nonneg _)

def J (w v : D.Weight) : D.V →L[ℂ] D.next.V := LinearMap.toContinuousLinearMap
  { toFun := fun x => D.pair (w.changeTo v x) x
    map_add' := by
      intro x y
      funext i
      rcases i with i | i | p <;> simp [pair]
    map_smul' := by
      intro a x
      funext i
      rcases i with i | i | p <;> simp [pair] }

def U : D.V →L[ℂ] D.next.V := LinearMap.toContinuousLinearMap
  { toFun := fun x => D.pair 0 x
    map_add' := by
      intro x y
      funext i
      rcases i with i | i | p <;> simp [pair]
    map_smul' := by
      intro a x
      funext i
      rcases i with i | i | p <;> simp [pair] }

theorem J_apply (w v : D.Weight) (x : D.V) : D.J w v x = D.pair (w.changeTo v x) x := rfl
theorem U_apply (x : D.V) : D.U x = D.pair 0 x := rfl

theorem J_iso {w v : D.Weight} (h : v.Cheaper w) (x : D.V) : ‖D.J w v x‖ = ‖x‖ := by
  rw [J_apply, pair_norm, max_eq_right ((w.half v h x).trans (half_le_self (norm_nonneg _)))]

theorem U_iso (x : D.V) : ‖D.U x‖ = ‖x‖ := by
  rw [U_apply, pair_norm, norm_zero, max_eq_right (norm_nonneg _)]

theorem apart {w v : D.Weight} (h : v.Cheaper w) (x y : D.V) :
    ‖D.J w v x - D.U y‖ ≤ max (‖x‖ / 2) ‖x-y‖ := by
  rw [J_apply, U_apply, pair_sub, sub_zero, pair_norm]
  exact max_le_max (w.half v h x) le_rfl


theorem block_formula (x y : D.Weight) (z h : D.next.V) :
    Table.mul (D.block x.tab y.tab) z h =
      D.pair (x.M (D.L z) (D.L h)) (y.M (D.P z) (D.P h)) := by
  funext k
  rcases k with k | k | p <;>
    simp only [Table.mul_apply, Fintype.sum_sum_type, block, pair, Weight.formula,
      Complex.ofReal_zero, zero_mul, sum_const_zero, add_zero, zero_add] <;> rfl

theorem block_bound {x y : D.Weight} {c : ℝ} (hc : 0 ≤ c)
    (hx : x.Bounded c) (hy : y.Bounded c) (z h : D.next.V) :
    ‖Table.mul (D.block x.tab y.tab) z h‖ ≤ c * ‖z‖ * ‖h‖ := by
  rw [block_formula, pair_norm]
  exact max_le
    ((hx _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (D.L_le z) hc)
      (D.L_le h) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))))
    ((hy _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (D.P_le z) hc)
      (D.P_le h) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))))

theorem block_diag (w v : D.Weight) (x y : D.V) :
    Table.mul (D.block v.tab w.tab) (D.J w v x) (D.J w v y) = D.J w v (w.M x y) := by
  rw [block_formula, J_apply, J_apply, J_apply, L_pair, L_pair, P_pair, P_pair, w.intertwine]

theorem block_prop (w v : D.Weight) (z : D.next.V) (x : D.V) :
    Table.mul (D.block v.tab w.tab) z (D.U x) = D.U (w.M (D.P z) x) := by
  rw [block_formula, U_apply, U_apply, L_pair, P_pair, map_zero]

theorem high_in_range (w : D.next.Weight) (z : D.next.V) (nz : D.L z ≠ 0)
    (b : D.V) : ∃ h, w.M z h = D.U b := by
  obtain ⟨i, hi⟩ : ∃ i, D.L z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  apply w.division z (D.U b) (D.low i) hi
  rintro (j | j | ⟨j,k⟩)
  · intro h
    exact (h rfl).elim
  · exact fun _ => D.low_high i j
  · intro h
    exact (h rfl).elim

variable {D}
theorem compare_weights {w v u : D.Weight} (wv : v.Cheaper w) (vu : u.Cheaper v)
    {r : ℝ} (hr : 0 < r) :
    (D.extendW u v (by norm_num : (0 : ℝ) < 1/2) r hr).Cheaper
      (D.extendW v w zero_lt_one r hr) := by
  rintro (i | j | ⟨i,j⟩)
  · change u i * r^D.weightDegree (D.low i) ≤ v i * r^D.weightDegree (D.low i) / 2
    simpa using vu i
  · change v j * r^D.weightDegree (D.high j) ≤ w j * r^D.weightDegree (D.high j) / 2
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (wv j) (by positivity)
  · change (1/2 : ℝ) * r^D.weightDegree (D.mix i j) ≤ 1 * r^D.weightDegree (D.mix i j) / 2
    exact le_of_eq (by ring)

theorem persist (w v u : D.Weight) {r : ℝ} (hr : 0 < r) (z : D.next.V) :
    ‖w.changeTo v (D.P z)‖ ≤
      ‖(D.extendW v w zero_lt_one r hr).changeTo
         (D.extendW u v (by norm_num : (0 : ℝ) < 1/2) r hr) z‖ := by
  apply le_trans _ (D.P_le _)
  apply le_of_eq
  congr 1
  funext i
  change ((v i / w i : ℝ) : ℂ) * z (D.high i) =
    ((v i * r ^ D.weightDegree (D.high i) / (w i * r ^ D.weightDegree (D.high i)) : ℝ) : ℂ)
      * z (D.high i)
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

end EideticIdeal.Layout

