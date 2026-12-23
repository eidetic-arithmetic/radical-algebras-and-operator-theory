import EideticStage

/-!
# Finite prices and the order of choice

No uniform bound for exact division is assumed. Use a finite subcover
on a compact set of tests, then decrease the remaining allowance.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Set
namespace EideticIdeal

namespace Step
variable {s t : Stage} {δ : ℝ} (e : Step s t δ)

def relax {d : ℝ} (h : δ ≤ d) : Step s t d where
  J := e.J
  U := e.U
  P := e.P
  L := e.L
  J_iso := e.J_iso
  U_iso := e.U_iso
  P_contr := e.P_contr
  L_contr := e.L_contr
  retract := e.retract
  see := e.see
  persist := e.persist
  apart := e.apart
  diag := fun x y => (e.diag x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))
  push := fun z y => (e.push z y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))
  reach := e.reach
  grows := e.grows

theorem budget (n : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ r ≤ a / 2 ∧
      ∀ (z : t.V) (b : s.V), ‖z‖ ≤ 1 → 1 / ((n : ℝ) + 1) ≤ ‖e.L z‖ → ‖b‖ ≤ 1 →
      ∃ h, ‖t.M z h - e.U b‖ ≤ 1/16 ∧ r * ‖h‖ ≤ 1/16 := by
  let K : Set (t.V × s.V) :=
    (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ∩
      {p | 1 / ((n : ℝ) + 1) ≤ ‖e.L p.1‖}
  have hc : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (e.L.continuous.comp continuous_fst).norm)
  let O (h : t.V) : Set (t.V × s.V) := {p | ‖t.M h p.1 - e.U p.2‖ < 1/16}
  have ho (h : t.V) : IsOpen (O h) :=
    isOpen_lt (((t.M h).continuous.comp continuous_fst).sub
      (e.U.continuous.comp continuous_snd)).norm continuous_const
  have cover : K ⊆ ⋃ h, O h := by
    rintro ⟨z, b⟩ ⟨_, test⟩
    have pos : 0 < ‖e.L z‖ :=
      lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1)) test
    obtain ⟨h, eq⟩ := e.reach z (norm_pos_iff.mp pos) b
    apply mem_iUnion.mpr
    refine ⟨h, ?_⟩
    change ‖t.M h z - e.U b‖ < 1/16
    rw [t.comm, eq, sub_self, norm_zero]
    norm_num
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover O ho cover
  let C := 1 + ∑ h ∈ F, ‖h‖
  have hC : 0 < C := by dsimp [C]; positivity
  let r := min (a / 2) ((1/16) / C)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, min_le_left _ _, fun z b hz test hb => ?_⟩
  have pair : (z, b) ∈ K :=
    ⟨⟨by simpa [Metric.mem_closedBall] using hz, by simpa [Metric.mem_closedBall] using hb⟩, test⟩
  obtain ⟨h, h'⟩ := mem_iUnion.mp (hF pair)
  obtain ⟨mem, good⟩ := mem_iUnion.mp h'
  have norm : ‖h‖ ≤ C :=
    (Finset.single_le_sum (f := fun v : t.V => ‖v‖) (fun _ _ => norm_nonneg _) mem).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨h, ?_, ?_⟩
  · rw [t.comm]
    exact le_of_lt good
  · exact (mul_le_mul_of_nonneg_left norm hr.le).trans
      ((le_div_iff₀ hC).mp (min_le_right _ _))

end Step


/-- A supply contains only local data. The tolerance is given before
the next stage is chosen. It imposes no upper bound on division costs. -/
structure Supply where
  A : Type 1
  stage : A → Stage
  start : A
  advance : ∀ a (δ : ℝ), 0 < δ → ∃ b, Nonempty (Step (stage a) (stage b) δ)

namespace Supply
variable (D : Supply)

structure State where
  a : D.A
  r : ℝ
  pos : 0 < r

abbrev State.E {D : Supply} (u : D.State) := D.stage u.a

structure Link {D : Supply} (n : ℕ) (u v : D.State) where
  small : v.r ≤ u.r / 2
  e : Step u.E v.E (u.r - v.r)
  paid : ∀ (z : v.E.V) (b : u.E.V),
    ‖z‖ ≤ 1 → 1 / ((n : ℝ) + 1) ≤ ‖e.L z‖ → ‖b‖ ≤ 1 →
    ∃ h, ‖v.E.M z h - e.U b‖ ≤ 1/16 ∧ v.r * ‖h‖ ≤ 1/16

def nextState (n : ℕ) (u : D.State) : Σ v : D.State, Link n u v := by
  apply Classical.choice
  obtain ⟨b, ⟨e⟩⟩ := D.advance u.a (u.r/2) (half_pos u.pos)
  obtain ⟨r, hr, le, cost⟩ := e.budget n u.r u.pos
  have h : u.r / 2 ≤ u.r - r := by linarith
  exact ⟨⟨⟨b, r, hr⟩, ⟨le, e.relax h, cost⟩⟩⟩

def path : ℕ → D.State
  | 0 => ⟨D.start, 1, zero_lt_one⟩
  | n+1 => (D.nextState n (path n)).1

def move (n : ℕ) : Link n (D.path n) (D.path (n+1)) := (D.nextState n (D.path n)).2

theorem geometric (n : ℕ) : (D.path n).r ≤ (1/2 : ℝ) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact le_refl _
  | succ n ih =>
    rw [pow_succ]
    exact (D.move n).small.trans (by linarith)

def build : Tower where
  S n := (D.path n).E
  r n := (D.path n).r
  nonneg n := (D.path n).pos.le
  drops n := (D.move n).small.trans (half_le_self (D.path n).pos.le)
  small := squeeze_zero (fun n => (D.path n).pos.le) D.geometric
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  e n := (D.move n).e
  price n := (D.move n).paid

end Supply
end EideticIdeal

