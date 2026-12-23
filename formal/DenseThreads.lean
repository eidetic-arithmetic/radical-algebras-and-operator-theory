import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- A countable inverse sequence of continuous dense maps between copies of
   a complete metric space admits coherent choices starting densely. -/
set_option autoImplicit false
open Filter Topology Set

namespace ClosedPrime
variable {X : Type} [MetricSpace X] (T : ℕ → X → X)

private def path (i : ℕ) : ℕ → X → X
  | 0 => id
  | k + 1 => T i ∘ path (i+1) k

omit [MetricSpace X] in
private lemma path_last (i k : ℕ) (x : X) :
    path T i (k+1) x = path T i k (T (i+k) x) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change T i (path T (i+1) (k+1) x) = T i (path T (i+1) k (T (i+k.succ) x))
    rw [ih, show i + 1 + k = i + k.succ by omega]

private lemma cont_path (h : ∀ n, Continuous (T n)) (i k : ℕ) :
    Continuous (path T i k) := by
  induction k generalizing i with
  | zero => exact continuous_id
  | succ k ih => exact (h i).comp (ih (i+1))

theorem dense_threads [CompleteSpace X] (hc : ∀ n, Continuous (T n)) (hd : ∀ n, DenseRange (T n))
    (a : X) {ε : ℝ} (he : 0 < ε) :
    ∃ x : ℕ → X, dist a (x 0) < ε ∧ ∀ i, x i = T i (x (i+1)) := by
  have step (n : ℕ) (b : X) :
      ∃ c : X, ∀ i ∈ Iic n, dist (path T i (n-i) b) (path T i (n-i) (T n c)) <
        ε / 3 * (1/2 : ℝ)^(n-i) := by
    have near : ∀ᶠ z in 𝓝 b, ∀ i ∈ Iic n, dist (path T i (n-i) b) (path T i (n-i) z) <
        ε / 3 * (1/2 : ℝ)^(n-i) := by
      refine (eventually_all_finite (finite_Iic n)).mpr fun i _ => ?_
      have ht : ContinuousAt (fun z => dist (path T i (n-i) b) (path T i (n-i) z)) b :=
        (continuous_const.dist (cont_path T hc i (n-i))).continuousAt
      exact ht.eventually (gt_mem_nhds (by simp; positivity))
    obtain ⟨_, hz, c, rfl⟩ := mem_closure_iff_nhds.mp (hd n b) _ near
    exact ⟨c, hz⟩
  choose nextPt spec using step
  let y (n : ℕ) : X := Nat.rec (motive := fun _ => X) a nextPt n
  let z (i k : ℕ) := path T i k (y (i+k))
  have bound (i k : ℕ) :
      dist (z i k) (z i (k+1)) ≤ ε / 3 * (1/2 : ℝ)^k := by
    have h := (spec (i+k) (y (i+k)) i (mem_Iic.mpr (Nat.le_add_right i k))).le
    rw [Nat.add_sub_cancel_left] at h
    dsimp only [z]
    rw [path_last]
    exact h
  choose x hx using fun i => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) (bound i))
  refine ⟨x, ?_, fun i => ?_⟩
  · have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) (bound 0) (hx 0)
    change dist a (x 0) ≤ _ at h
    apply lt_of_le_of_lt h
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 1 - 1 / 2)]
    linarith
  have tail := (tendsto_add_atTop_iff_nat 1).mpr (hx i)
  have shift : (fun k => z i (k+1)) = T i ∘ z (i+1) := by
    funext k
    simp only [z, path, Function.comp_apply, show i+(k+1) = i+1+k by omega]
  rw [shift] at tail
  exact tendsto_nhds_unique tail ((hc i).continuousAt.tendsto.comp (hx (i+1)))

end ClosedPrime
