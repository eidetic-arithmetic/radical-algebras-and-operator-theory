import EideticPowers

/-!
# Two places for a power

The coordinates of the new space are the two old axes and the mixed
monomials. Their actual powers have exponents in radix d+1. A second
integer exponent, used only for pricing, will make every product away
from the two old axes as small as requested with a single parameter.
-/
set_option autoImplicit false
noncomputable section
namespace EideticIdeal.Layout
variable (D : Layout)

abbrev Slots := D.ι ⊕ D.ι ⊕ D.ι × D.ι
abbrev low (i : D.ι) : D.Slots := .inl i
abbrev high (i : D.ι) : D.Slots := .inr (.inl i)
abbrev mix (i j : D.ι) : D.Slots := .inr (.inr (i,j))

def a : D.Slots → ℕ
  | .inl i => D.deg i
  | .inr (.inl _) => 0
  | .inr (.inr (i,_)) => D.deg i
def b : D.Slots → ℕ
  | .inl _ => 0
  | .inr (.inl j) => D.deg j
  | .inr (.inr (_,j)) => D.deg j

theorem a_le (i : D.Slots) : D.a i ≤ D.d := by
  rcases i with i | i | ⟨i,j⟩ <;> simp [a, D.le]

theorem b_le (i : D.Slots) : D.b i ≤ D.d := by
  rcases i with i | i | ⟨i,j⟩ <;> simp [b, D.le]

theorem length_pos (i : D.Slots) : 0 < D.a i + D.b i := by
  rcases i with i | i | ⟨i,j⟩ <;> simp [a, b, D.pos]

theorem pair_inj {i j : D.Slots} (ha : D.a i = D.a j) (hb : D.b i = D.b j) : i = j := by
  have nz (x : D.ι) : D.deg x ≠ 0 := (D.pos x).ne'
  rcases i with i | i | ⟨i,k⟩ <;> rcases j with j | j | ⟨j,l⟩ <;>
    simp_all [a, b, Ne.symm (nz _), D.inj.eq_iff]

def degree (i : D.Slots) := D.a i + (D.d + 1) * D.b i

theorem radix_lt {i j : D.Slots} (lt : D.b i < D.b j) : D.degree i < D.degree j := by
  have h := Nat.mul_le_mul_left (D.d+1) lt
  rw [Nat.mul_succ] at h
  unfold degree
  have := D.a_le i
  omega

theorem degree_inj : Function.Injective D.degree := by
  intro i j h
  have hb : D.b i = D.b j := le_antisymm
    (le_of_not_gt fun g => h.symm.not_lt (D.radix_lt g))
    (le_of_not_gt fun g => h.not_lt (D.radix_lt g))
  unfold degree at h
  rw [hb] at h
  exact D.pair_inj (Nat.add_right_cancel h) hb

abbrev next : Layout where
  ι := D.Slots
  fin := inferInstance
  d := D.d + (D.d + D.d * D.d)
  card := by simp [Slots, D.card]
  nonzero := Nat.add_pos_left D.nonzero _
  deg := D.degree
  pos i := by
    have h : D.b i ≤ (D.d + 1) * D.b i := Nat.le_mul_of_pos_left _ (by omega)
    have := D.length_pos i
    unfold degree
    omega
  le i := by
    have h := Nat.mul_le_mul_left (D.d+1) (D.b_le i)
    rw [add_mul D.d 1 D.d, one_mul] at h
    have := D.a_le i
    unfold degree
    omega
  inj := D.degree_inj

theorem bigger : Fintype.card D.ι < Fintype.card D.next.ι := by
  rw [D.card, D.next.card]
  change D.d < D.d + (D.d + D.d * D.d)
  have := D.nonzero
  omega

theorem low_high (i j : D.ι) : D.next.deg (D.low i) < D.next.deg (D.high j) :=
  D.radix_lt (D.pos j)

theorem carry {i j k : D.Slots} (eq : D.degree i + D.degree j = D.degree k) :
    D.b i + D.b j < D.b k ∨ (D.b i + D.b j = D.b k ∧ D.a i + D.a j = D.a k) := by
  unfold degree at eq
  have add : D.a i + D.a j + (D.d+1) * (D.b i+D.b j) =
      D.a k + (D.d+1) * D.b k := by rw [mul_add]; omega
  rcases lt_trichotomy (D.b i+D.b j) (D.b k) with h | h | h
  · exact Or.inl h
  · rw [h] at add
    exact Or.inr ⟨h, Nat.add_right_cancel add⟩
  · have h' := Nat.mul_le_mul_left (D.d+1) h
    rw [Nat.mul_succ] at h'
    have := D.a_le k
    omega


def cost (i : D.Slots) : ℕ :=
  if D.a i = 0 ∨ D.b i = 0 then 0 else D.a i + D.b i - 1

def weightDegree (i : D.Slots) := (4*D.d+1) * D.b i + D.cost i

theorem cost_lt (i : D.Slots) : D.cost i < D.a i + D.b i := by
  have := D.length_pos i
  unfold cost
  split <;> omega

theorem cost_le (i : D.Slots) : D.cost i ≤ 2*D.d := by
  have := D.cost_lt i
  have := D.a_le i
  have := D.b_le i
  omega

theorem zero_b {i : D.Slots} (h : D.b i = 0) : ∃ j, i = D.low j := by
  rcases i with j | j | ⟨j,k⟩ <;> simp [low, b, (D.pos _).ne'] at *

theorem zero_a {i : D.Slots} (h : D.a i = 0) : ∃ j, i = D.high j := by
  rcases i with j | j | ⟨j,k⟩ <;> simp [high, a, (D.pos _).ne'] at *

@[simp] theorem degree_low (i : D.ι) : D.degree (D.low i) = D.deg i := by
  simp [degree, a, b]
@[simp] theorem degree_high (i : D.ι) : D.degree (D.high i) = (D.d+1)*D.deg i := by
  simp [degree, a, b]
@[simp] theorem weight_low (i : D.ι) : D.weightDegree (D.low i) = 0 := by
  simp [weightDegree, cost, b, low]
@[simp] theorem weight_high (i : D.ι) : D.weightDegree (D.high i) = (4*D.d+1)*D.deg i := by
  simp [weightDegree, cost, a, b]

theorem gap {i j k : D.Slots} (eq : D.degree i + D.degree j = D.degree k) :
    (∃ r s t, i = D.low r ∧ j = D.low s ∧ k = D.low t) ∨
    (∃ r s t, i = D.high r ∧ j = D.high s ∧ k = D.high t) ∨
    D.weightDegree i + D.weightDegree j < D.weightDegree k := by
  rcases D.carry eq with h | ⟨hb, ha⟩
  · right; right
    have lift := Nat.mul_le_mul_left (4*D.d+1) h
    rw [Nat.mul_succ, mul_add] at lift
    have := D.cost_le i
    have := D.cost_le j
    unfold weightDegree
    omega
  by_cases low : D.b k = 0
  · obtain ⟨r, hr⟩ := D.zero_b (i := i) (by omega)
    obtain ⟨s, hs⟩ := D.zero_b (i := j) (by omega)
    obtain ⟨t, ht⟩ := D.zero_b low
    exact Or.inl ⟨r,s,t,hr,hs,ht⟩
  by_cases high : D.a k = 0
  · obtain ⟨r, hr⟩ := D.zero_a (i := i) (by omega)
    obtain ⟨s, hs⟩ := D.zero_a (i := j) (by omega)
    obtain ⟨t, ht⟩ := D.zero_a high
    exact Or.inr (Or.inl ⟨r,s,t,hr,hs,ht⟩)
  right; right
  have he : D.cost k = D.a k + D.b k - 1 := ite_eq_right (not_or.mpr ⟨high, low⟩)
  have p := D.cost_lt i
  have q := D.cost_lt j
  unfold weightDegree
  rw [← hb, mul_add (4*D.d+1)]
  omega

end EideticIdeal.Layout

