import EideticTable
import Mathlib.Tactic.FieldSimp

/-!
# Truncated powers in arbitrary positive weights

The coordinate indexed by i represents degree deg i. Weight w i means
that the raw power of this degree has coordinate w i, so the sup norm
is already the intended norm. There is no constant term.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace EideticIdeal

structure Layout where
  ι : Type
  fin : Fintype ι
  d : ℕ
  card : Fintype.card ι = d
  nonzero : 0 < d
  deg : ι → ℕ
  pos : ∀ i, 0 < deg i
  le : ∀ i, deg i ≤ d
  inj : Function.Injective deg

attribute [instance] Layout.fin

namespace Layout
variable (D : Layout)

abbrev V := D.ι → ℂ

theorem onto {m : ℕ} (hm : 0 < m) (hd : m ≤ D.d) : ∃ i, D.deg i = m := by
  let f : D.ι → Fin D.d := fun i => ⟨D.deg i - 1, by have := D.le i; have := D.pos i; omega⟩
  have h : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by rw [D.card, Fintype.card_fin]⟩
    intro i j h
    have he : D.deg i - 1 = D.deg j - 1 := congrArg Fin.val h
    apply D.inj
    have := D.pos i
    have := D.pos j
    omega
  obtain ⟨i, e⟩ := h.2 ⟨m - 1, by omega⟩
  have he : D.deg i - 1 = m - 1 := congrArg Fin.val e
  have := D.pos i
  exact ⟨i, by omega⟩

structure Weight where
  val : D.ι → ℝ
  pos : ∀ i, 0 < val i

end Layout
namespace Layout.Weight
variable {D : Layout} (w : D.Weight)

instance : CoeFun D.Weight (fun _ => D.ι → ℝ) := ⟨Weight.val⟩

theorem nz (i : D.ι) : w i ≠ 0 := (w.pos i).ne'
theorem cnz (i : D.ι) : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (w.nz i)

def tab : Table D.ι := fun i j k =>
  if D.deg i + D.deg j = D.deg k then w k / (w i * w j) else 0

def M : D.V →L[ℂ] D.V →L[ℂ] D.V := Table.mul w.tab

theorem formula (x y : D.V) (k : D.ι) :
    w.M x y k = ∑ i, ∑ j, (w.tab i j k : ℂ) * x i * y j := rfl

def base (m : ℕ) : D.V := fun i => if D.deg i = m then (w i : ℂ) else 0

theorem base_own (i : D.ι) : w.base (D.deg i) i = w i := ite_eq_left rfl

theorem base_other {i j : D.ι} (h : i ≠ j) : w.base (D.deg j) i = 0 :=
  ite_eq_right (D.inj.ne h)

theorem base_high {m : ℕ} (hm : D.d < m) : w.base m = 0 := by
  funext i
  exact ite_eq_right (ne_of_lt (lt_of_le_of_lt (D.le i) hm))

def coeff (x : D.V) (i : D.ι) := x i / (w i : ℂ)

theorem expand (x : D.V) : ∑ i, w.coeff x i • w.base (D.deg i) = x := by
  classical
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · rw [Pi.smul_apply, base_own, smul_eq_mul]
    exact div_mul_cancel₀ _ (w.cnz k)
  · intro i _ h
    rw [Pi.smul_apply, base_other w (Ne.symm h), smul_zero]
  · simp

theorem monomial (i j : D.ι) :
    w.M (w.base (D.deg i)) (w.base (D.deg j)) = w.base (D.deg i + D.deg j) := by
  classical
  funext k
  rw [formula, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [base_own, base_own]
      by_cases he : D.deg i + D.deg j = D.deg k
      · rw [tab, ite_eq_left he, base, ite_eq_left he.symm, Complex.ofReal_div, Complex.ofReal_mul,
          mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (w.cnz i) (w.cnz j))]
      · simp [tab, base, he, Ne.symm he]
    · intro a _ ha
      rw [base_other w ha, mul_zero]
    · simp
  · intro a _ ha
    simp [base_other w ha]
  · simp

theorem power {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    w.M (w.base m) (w.base n) = w.base (m+n) := by
  rcases le_or_gt m D.d with h | h
  · rcases le_or_gt n D.d with h' | h'
    · obtain ⟨i, rfl⟩ := D.onto hm h
      obtain ⟨j, rfl⟩ := D.onto hn h'
      exact w.monomial i j
    · rw [w.base_high h', map_zero, w.base_high (show D.d < m+n by omega)]
  · rw [w.base_high h, map_zero, zero_apply, w.base_high (show D.d < m+n by omega)]

theorem comm (x y : D.V) : w.M x y = w.M y x := by
  funext k
  rw [formula, formula, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : w.tab i j k = w.tab j i k := by
    simp only [tab, Nat.add_comm (D.deg i) (D.deg j), mul_comm (w i) (w j)]
  rw [h]
  ring

theorem assoc (x y z : D.V) : w.M (w.M x y) z = w.M x (w.M y z) := by
  rw [← w.expand x, ← w.expand y, ← w.expand z]
  simp only [map_sum, sum_apply, map_smul, smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w.monomial, w.monomial, w.power (Nat.add_pos_left (D.pos k) _) (D.pos i),
    w.power (D.pos k) (Nat.add_pos_left (D.pos j) _), Nat.add_assoc]


/-- Downward elimination. No continuity or inverse estimate is needed. -/
theorem reaches_basis (z : D.V) (i : D.ι) (hi : z i ≠ 0)
    (least : ∀ j, z j ≠ 0 → D.deg i ≤ D.deg j)
    (m : ℕ) (hm : D.deg i < m) :
    w.base m ∈ LinearMap.range (w.M z).toLinearMap := by
  classical
  let A := LinearMap.range (w.M z).toLinearMap
  suffices ∀ n k : ℕ, D.d - k = n → D.deg i < k → w.base k ∈ A from this _ m rfl hm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k dist hk
    by_cases high : D.d < k
    · rw [w.base_high high]
      exact A.zero_mem
    let l := k - D.deg i
    have lp : 0 < l := Nat.sub_pos_of_lt hk
    let f (j : D.ι) := w.coeff z j • w.base (D.deg j + l)
    have total : ∑ j, f j ∈ A := by
      refine ⟨w.base l, ?_⟩
      change w.M z (w.base l) = ∑ j, f j
      conv_lhs => rw [← w.expand z]
      simp only [map_sum, sum_apply, map_smul, smul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [w.power (D.pos j) lp]
    have rest : ∑ j ∈ univ.erase i, f j ∈ A := by
      apply A.sum_mem
      intro j hj
      by_cases zero : z j = 0
      · simp [f, coeff, zero]
      have lt : D.deg i < D.deg j := lt_of_le_of_ne (least j zero)
        (D.inj.ne (Ne.symm (Finset.mem_erase.mp hj).1))
      refine A.smul_mem _ ?_
      by_cases top : D.d < D.deg j + l
      · rw [w.base_high top]
        exact A.zero_mem
      apply ih (D.d - (D.deg j + l)) _ _ rfl <;> unfold l at * <;> omega
    rw [← Finset.add_sum_erase univ f (mem_univ i)] at total
    have head : f i ∈ A := by simpa only [add_sub_cancel_right] using A.sub_mem total rest
    unfold f at head
    rw [Nat.add_sub_of_le hk.le] at head
    exact (A.smul_mem_iff (div_ne_zero hi (w.cnz i))).mp head

/-- Every vector strictly above any nonzero coordinate of z is divisible by z. -/
theorem division (z b : D.V) (i : D.ι) (hi : z i ≠ 0)
    (high : ∀ j, b j ≠ 0 → D.deg i < D.deg j) :
    ∃ h, w.M z h = b := by
  classical
  have exists_deg : ∃ m, ∃ k, D.deg k = m ∧ z k ≠ 0 := ⟨_, i, rfl, hi⟩
  obtain ⟨k, hk, nz⟩ := Nat.find_spec exists_deg
  have least (j : D.ι) (h : z j ≠ 0) : D.deg k ≤ D.deg j := by
    rw [hk]
    exact Nat.find_min' exists_deg ⟨j, rfl, h⟩
  let A := LinearMap.range (w.M z).toLinearMap
  change b ∈ A
  rw [← w.expand b]
  apply A.sum_mem
  intro j _
  by_cases h : b j = 0
  · simp [coeff, h]
  exact A.smul_mem _ (w.reaches_basis z k nz least _
    (lt_of_le_of_lt (least i hi) (high j h)))

end Layout.Weight
end EideticIdeal

