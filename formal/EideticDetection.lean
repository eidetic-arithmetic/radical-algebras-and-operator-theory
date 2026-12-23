import EideticProduct

/-!
# A nonzero state eventually passes every later test

The weak measurement may be arbitrarily small. At a single coordinate
it is positive and its lower bound survives all the later projections.
A separate limit controls the cost of using that measurement.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace EideticIdeal.Tower.Frame
variable {T : Tower} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (R : T.Frame Y)

theorem seen {x : Y} (hx : x ≠ 0) : ∃ k, R.p k x ≠ 0 := by
  by_contra! h
  have z : Tendsto (fun n => R.i n (R.p n x)) atTop (𝓝 0) := by
    simp [h]
  exact hx (tendsto_nhds_unique (R.converges x) z)

theorem grows_weak (x : Y) : Monotone (fun n => (T.S n).q (R.p n x)) := by
  apply monotone_nat_of_le_succ
  intro n
  simpa only [R.consistent] using (T.e n).persist (R.p (n+1) x)

theorem error_tends (x : Y) :
    Tendsto (fun n => ‖x - R.i n (R.p n x)‖) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    ((tendsto_const_nhds (x := x) (f := atTop)).sub (R.converges x)).norm

theorem transfer (x : Y) (n : ℕ) :
    (T.S n).q (R.p n x) ≤ ‖x - R.i n (R.p n x)‖ + ‖(T.e n).L (R.p (n+1) x)‖ := by
  rw [← (T.e n).see]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
  rw [← map_sub]
  refine ((T.e n).L_contr _).trans ?_
  have pr := R.contr (n+1) (R.i (n+1) ((T.e n).J (R.p n x)) - x)
  rw [map_sub, R.retract, R.step, norm_sub_rev (R.i n _)] at pr
  exact pr

theorem detected {x : Y} (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ‖(T.e n).L (R.p (n+1) x)‖ := by
  obtain ⟨k, hk⟩ := R.seen hx
  have pos := (T.S k).separates _ hk
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + ‖x - R.i n (R.p n x)‖)
      atTop (𝓝 0) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.add (R.error_tends x)
  filter_upwards [eventually_ge_atTop k, small.eventually (gt_mem_nhds pos)] with n hn bound
  have h : 1 / ((n : ℝ) + 1) + ‖x - R.i n (R.p n x)‖ < (T.S k).q (R.p k x) := bound
  have step : (T.S k).q (R.p k x) ≤ (T.S n).q (R.p n x) := R.grows_weak x hn
  linarith only [h, step, R.transfer x n]


/-- Move both the target and the auxiliary multiplier. The two estimates
do different things. The first takes a maximum, the second telescopes. -/
theorem transport (x : Y) (hx : ‖x‖ ≤ 1) {n : ℕ}
    (b : T.V n) (hb : ‖b‖ ≤ 1) (h : T.V (n+1))
    (eq : ‖(T.S (n+1)).M (R.p (n+1) x) h - (T.e n).U b‖ ≤ 1/16)
    {m : ℕ} (hm : n+1 ≤ m) :
    ∃ c v : T.V m, ‖v‖ = ‖h‖ ∧ ‖T.up (Nat.le_of_succ_le hm) b - c‖ ≤ 1/2 ∧
      ‖(T.S m).M (R.p m x) v - c‖ ≤ 1/16 + (T.r (n+1) - T.r m) * ‖h‖ := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨(T.e n).U b, h, rfl, ?_, by simpa using eq⟩
    rw [up_succ T (le_refl n), up_self]
    refine ((T.e n).apart b b).trans (max_le ?_ ?_)
    · linarith
    · simp
  | succ m hm ih =>
    obtain ⟨c, v, norm, near, approx⟩ := ih
    refine ⟨(T.e m).U c, (T.e m).U v, ((T.e m).U_iso _).trans norm, ?_, ?_⟩
    · rw [up_succ T (Nat.le_of_succ_le hm)]
      refine ((T.e m).apart _ c).trans (max_le ?_ near)
      rw [T.norm_up]
      linarith
    · have prop := (T.e m).push (R.p (m+1) x) v
      rw [R.consistent, norm] at prop
      refine (norm_sub_le_norm_sub_add_norm_sub _
        ((T.e m).U ((T.S m).M (R.p m x) v)) _).trans ?_
      rw [← map_sub, (T.e m).U_iso]
      have leak : (T.r m - T.r (m+1)) * ‖R.p (m+1) x‖ * ‖h‖ ≤
           (T.r m - T.r (m+1)) * 1 * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((R.contr _ _).trans hx)
          (sub_nonneg.mpr (T.drops m))) (norm_nonneg _)
      exact (add_le_add (prop.trans leak) approx).trans (le_of_eq (by ring))

variable [CompleteSpace Y]

/-- The cost remaining at m is paid only once, on the exact
stage vector paired with the transported auxiliary multiplier. -/
theorem compare (x : Y) (hx : ‖x‖ ≤ 1) (m : ℕ) (v : T.V m) :
    ‖R.μ x (R.i m v) - R.i m ((T.S m).M (R.p m x) v)‖ ≤
      ‖x - R.i m (R.p m x)‖ * ‖v‖ + T.r m * ‖v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.μ (R.i m (R.p m x)) (R.i m v)) _).trans
    (add_le_add ?_ ?_)
  · simpa only [map_sub, sub_apply, R.iso] using
      R.bound (x - R.i m (R.p m x)) (R.i m v)
  · refine (R.tail _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_of_le_one_right (T.nonneg m) ((R.contr _ _).trans hx)


/-- The first multiplier is chosen *before* how far to move it. -/
theorem residual {x : Y} (hx : x ≠ 0) (ux : ‖x‖ ≤ 1) {y : Y} (uy : ‖y‖ ≤ 1) :
    ∃ w, ‖R.μ x w - y‖ ≤ 3/4 := by
  have pos : (0 : ℝ) < 1/16 := by norm_num
  obtain ⟨n, test, target⟩ :=
    ((R.detected hx).and ((R.error_tends y).eventually (gt_mem_nhds pos))).exists
  have tar : ‖y - R.i n (R.p n y)‖ < 1/16 := target
  obtain ⟨h, sol, cost⟩ := T.price n (R.p (n+1) x) (R.p n y) ((R.contr _ _).trans ux)
    test ((R.contr _ _).trans uy)
  have decay : Tendsto (fun m => ‖x - R.i m (R.p m x)‖ * ‖h‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (R.error_tends x).mul_const ‖h‖
  obtain ⟨m, hm, small⟩ := ((eventually_ge_atTop (n+1)).and
    (decay.eventually (gt_mem_nhds pos))).exists
  have err : ‖x - R.i m (R.p m x)‖ * ‖h‖ < 1/16 := small
  obtain ⟨c, v, norm, close, reaches⟩ := R.transport x ux (R.p n y) ((R.contr _ _).trans uy)
    h sol hm
  refine ⟨R.i m v, ?_⟩
  have total := R.compare x ux m v
  rw [norm] at total
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.i m ((T.S m).M (R.p m x) v)) _).trans ?_
  refine (add_le_add total (norm_sub_le_norm_sub_add_norm_sub _ (R.i m c) _)).trans ?_
  rw [← map_sub, R.iso]
  refine (add_le_add le_rfl (add_le_add reaches (norm_sub_le_norm_sub_add_norm_sub _
    (R.i n (R.p n y)) _))).trans ?_
  have near : ‖R.i m c - R.i n (R.p n y)‖ ≤ 1/2 := by
    rw [norm_sub_rev, ← R.same (Nat.le_of_succ_le hm), ← map_sub, R.iso]
    exact close
  rw [norm_sub_rev (R.i n (R.p n y)) y]
  linarith only [err, cost, tar, near]

end EideticIdeal.Tower.Frame

