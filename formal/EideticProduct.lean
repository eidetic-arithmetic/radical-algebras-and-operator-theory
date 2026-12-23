import EideticThreads

/-!
# The product on the completion

A telescoping estimate on pairs of finite states gives a uniform
allowance for all later products. On arbitrary pairs the modulus also
contains two projection errors. No connecting map is assumed multiplicative.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace EideticIdeal.Tower.Frame
variable {T : Tower} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (R : T.Frame Y)

include R in
theorem infinite : ¬ FiniteDimensional ℂ Y := by
  intro h
  have hc (n : ℕ) : n ≤ Fintype.card (T.S n).ι := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (T.e n).grows)
  let m := Module.finrank ℂ Y + 1
  have hi : Function.Injective (R.i m) :=
    Function.LeftInverse.injective (g := R.p m) (R.retract m)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at hle
  exact Nat.not_succ_le_self _ ((hc m).trans hle)

theorem same {n m : ℕ} (h : n ≤ m) (x : T.V n) : R.i m (T.up h x) = R.i n x := by
  induction m, h using Nat.le_induction with
  | base => rw [up_self]
  | succ m h ih => rw [up_succ T h, R.step, ih]

theorem later {n m : ℕ} (h : n ≤ m) (x : T.V n) :
    R.p m (R.i n x) = T.up h x := by
  rw [← R.same h, R.retract]

def B (n : ℕ) : Y →ₗ[ℂ] Y →ₗ[ℂ] Y :=
  LinearMap.mk₂ ℂ (fun x y => R.i n ((T.S n).M (R.p n x) (R.p n y)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem B_apply (n : ℕ) (x y : Y) :
    R.B n x y = R.i n ((T.S n).M (R.p n x) (R.p n y)) := rfl

theorem B_comm (n : ℕ) (x y : Y) : R.B n x y = R.B n y x := by
  rw [B_apply, B_apply, (T.S n).comm]

theorem B_assoc (n : ℕ) (x y z : Y) :
    R.B n (R.B n x y) z = R.B n x (R.B n y z) := by
  simp only [B_apply, R.retract, (T.S n).assoc]

theorem B_bound (n : ℕ) (x y : Y) : ‖R.B n x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [B_apply, R.iso]
  exact ((T.S n).bounded _ _).trans
    (mul_le_mul (R.contr n x) (R.contr n y) (norm_nonneg _) (norm_nonneg _))

theorem B_change (n : ℕ) (x y z w : Y) :
    ‖R.B n x y - R.B n z w‖ ≤ ‖x - z‖ * ‖y‖ + ‖z‖ * ‖y - w‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.B n z y) _).trans ?_
  exact add_le_add (by simpa only [map_sub, LinearMap.sub_apply] using R.B_bound n (x-z) y)
    (by simpa only [map_sub] using R.B_bound n z (y-w))

theorem finite_tail {n m : ℕ} (h : n ≤ m) (x y : T.V n) :
    ‖R.B m (R.i n x) (R.i n y) - R.i n ((T.S n).M x y)‖ ≤ (T.r n - T.r m) * ‖x‖ * ‖y‖ := by
  induction m, h using Nat.le_induction with
  | base => simp [B_apply, R.retract]
  | succ m h ih =>
    have one :
        ‖R.B (m+1) (R.i n x) (R.i n y) - R.B m (R.i n x) (R.i n y)‖ ≤
          (T.r m - T.r (m+1)) * ‖x‖ * ‖y‖ := by
      rw [B_apply, B_apply, R.later (Nat.le_succ_of_le h), R.later (Nat.le_succ_of_le h),
        R.later h, R.later h, up_succ T h, up_succ T h, ← R.step m, ← map_sub, R.iso]
      simpa only [T.norm_up] using (T.e m).diag (T.up h x) (T.up h y)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (R.B m (R.i n x) (R.i n y)) _).trans ?_
    refine (add_le_add one ih).trans ?_
    exact le_of_eq (by ring)

theorem Cauchy (x y : Y) : CauchySeq (fun n => R.B n x y) := by
  have ex := tendsto_iff_norm_sub_tendsto_zero.mp (R.converges x)
  have ey := tendsto_iff_norm_sub_tendsto_zero.mp (R.converges y)
  have lim := ((ex.mul_const ‖y‖).add (ey.const_mul ‖x‖)).add
    ((T.small.mul_const ‖x‖).mul_const ‖y‖)
  simp only [zero_mul, mul_zero, add_zero] at lim
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨n, fun m h => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
    (R.B m (R.i n (R.p n x)) (R.i n (R.p n y))) _) ?_
  refine lt_of_le_of_lt (add_le_add (R.B_change m _ _ _ _) (R.finite_tail h _ _)) ?_
  rw [norm_sub_rev x, norm_sub_rev y, R.iso]
  refine lt_of_le_of_lt (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (R.contr n x) (norm_nonneg _))) ?_) hn
  exact mul_le_mul (mul_le_mul (sub_le_self _ (T.nonneg m)) (R.contr n x)
    (norm_nonneg _) (T.nonneg n)) (R.contr n y) (norm_nonneg _)
    (mul_nonneg (T.nonneg n) (norm_nonneg _))


variable [CompleteSpace Y]

def limit (x y : Y) := Classical.choose (cauchySeq_tendsto_of_complete (R.Cauchy x y))

theorem tends (x y : Y) : Tendsto (fun n => R.B n x y) atTop (𝓝 (R.limit x y)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (R.Cauchy x y))

theorem lim_bound (x y : Y) : ‖R.limit x y‖ ≤ ‖x‖ * ‖y‖ :=
  le_of_tendsto' (R.tends x y).norm (fun n => R.B_bound n x y)

def bilinear : Y →ₗ[ℂ] Y →ₗ[ℂ] Y :=
  LinearMap.mk₂ ℂ R.limit
    (fun a b c => tendsto_nhds_unique (R.tends _ _) (by
      simpa only [map_add, LinearMap.add_apply] using (R.tends a c).add (R.tends b c)))
    (fun a b c => tendsto_nhds_unique (R.tends _ _) (by
      simpa only [map_smul, LinearMap.smul_apply] using (R.tends b c).const_smul a))
    (fun a b c => tendsto_nhds_unique (R.tends _ _) (by
      simpa only [map_add] using (R.tends a b).add (R.tends a c)))
    (fun a b c => tendsto_nhds_unique (R.tends _ _) (by
      simpa only [map_smul] using (R.tends b c).const_smul a))

def μ : Y →L[ℂ] Y →L[ℂ] Y :=
  R.bilinear.mkContinuous₂ 1 (fun x y => by rw [one_mul]; exact R.lim_bound x y)

theorem converges_mul (x y : Y) : Tendsto (fun n => R.B n x y) atTop (𝓝 (R.μ x y)) :=
  R.tends x y

theorem bound (x y : Y) : ‖R.μ x y‖ ≤ ‖x‖ * ‖y‖ := R.lim_bound x y

theorem contractive : ‖R.μ‖ ≤ 1 :=
  R.μ.opNorm_le_bound₂ zero_le_one (fun x y => by rw [one_mul]; exact R.bound x y)

theorem comm (x y : Y) : R.μ x y = R.μ y x :=
  tendsto_nhds_unique (R.converges_mul x y)
    ((R.converges_mul y x).congr (fun n => R.B_comm n y x))

theorem moving {u : ℕ → Y} {x : Y} (h : Tendsto u atTop (𝓝 x)) (y : Y) :
    Tendsto (fun n => R.B n (u n) y) atTop (𝓝 (R.μ x y)) := by
  have d : Tendsto (fun n => R.B n (u n) y - R.B n x y) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖u n - x‖ * ‖y‖) ?_ ?_
    · intro n
      simpa only [map_sub, LinearMap.sub_apply] using R.B_bound n (u n - x) y
    · simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const ‖y‖
  simpa only [sub_add_cancel, zero_add] using d.add (R.converges_mul x y)

theorem assoc (x y z : Y) : R.μ (R.μ x y) z = R.μ x (R.μ y z) := by
  rw [R.comm x (R.μ y z)]
  apply tendsto_nhds_unique (R.moving (R.converges_mul x y) z)
  refine (R.moving (R.converges_mul y z) x).congr ?_
  intro n
  rw [R.B_assoc n x y z, R.B_comm n x (R.B n y z)]

theorem tail (n : ℕ) (x y : T.V n) :
    ‖R.μ (R.i n x) (R.i n y) - R.i n ((T.S n).M x y)‖ ≤ T.r n * ‖x‖ * ‖y‖ := by
  refine le_of_tendsto ((R.converges_mul (R.i n x) (R.i n y)).sub tendsto_const_nhds).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (R.finite_tail hm x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (T.nonneg m)) (norm_nonneg _)) (norm_nonneg _))

end EideticIdeal.Tower.Frame

