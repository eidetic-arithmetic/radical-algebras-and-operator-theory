import EideticDigits

/-!
# Suppressing unwanted structure constants

A general diagonal scaling sends every entry with strictly positive
excess exponent to zero. On the two axes the exponents add exactly.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace EideticIdeal.Layout

namespace Weight
variable {D : Layout} (w : D.Weight) (l : D.ι → ℕ)

def scaled (r : ℝ) (hr : 0 < r) : D.Weight where
  val i := w i * r ^ l i
  pos i := mul_pos (w.pos i) (pow_pos hr _)

theorem ratio (i j k : D.ι) (h : D.deg i + D.deg j = D.deg k)
    (h' : l i + l j ≤ l k) (r : ℝ) (hr : 0 < r) :
    (w.scaled l r hr).tab i j k = w.tab i j k * r^(l k - (l i+l j)) := by
  simp only [tab, ite_eq_left h, scaled]
  rw [mul_mul_mul_comm (w i), ← pow_add, ← div_mul_div_comm,
    pow_sub₀ _ hr.ne' h', div_eq_mul_inv (r ^ l k)]

theorem suppress (i j k : D.ι) (h : D.deg i + D.deg j = D.deg k)
    (h' : l i + l j < l k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ hr : 0 < r, |(w.scaled l r hr).tab i j k| ≤ η := by
  have small : Tendsto (fun r : ℝ => |w.tab i j k * r^(l k - (l i+l j))|)
      (𝓝 0) (𝓝 0) := by
    have hn := (Nat.sub_pos_of_lt h').ne'
    simpa only [zero_pow hn, mul_zero, abs_zero] using
      ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow (l k - (l i+l j))).const_mul (w.tab i j k) |>.abs
  filter_upwards [small.eventually (eventually_le_nhds hη)] with r bound
  intro hr
  rw [w.ratio l i j k h h'.le r hr]
  exact bound

end Weight

variable (D : Layout)

def block (x y : Table D.ι) : Table D.Slots
  | .inl i, .inl j, .inl k => x i j k
  | .inr (.inl i), .inr (.inl j), .inr (.inl k) => y i j k
  | _, _, _ => 0

def axes (x y : D.Weight) {c : ℝ} (hc : 0 < c) : D.next.Weight where
  val := fun i => match (i : D.Slots) with
    | .inl j => x j
    | .inr (.inl j) => y j
    | .inr (.inr _) => c
  pos := by
    rintro (i | i | i)
    · exact x.pos i
    · exact y.pos i
    · exact hc

abbrev extendW (x y : D.Weight) {c : ℝ} (hc : 0 < c) (r : ℝ) (hr : 0 < r) : D.next.Weight :=
  (D.axes x y hc).scaled D.weightDegree r hr

theorem support (x y : D.Weight) (i j k : D.Slots)
    (hne : D.block x.tab y.tab i j k ≠ 0) :
    D.degree i + D.degree j = D.degree k ∧
      D.weightDegree i + D.weightDegree j = D.weightDegree k := by
  rcases i with i | i | i <;> rcases j with j | j | j <;> rcases k with k | k | k <;>
    simp only [block, ne_eq, not_true_eq_false] at hne
  · have eq : D.deg i + D.deg j = D.deg k := by
      by_contra h
      simp [Weight.tab, h] at hne
    change D.degree (D.low i) + D.degree (D.low j) = D.degree (D.low k) ∧
      D.weightDegree (D.low i) + D.weightDegree (D.low j) = D.weightDegree (D.low k)
    simp [eq]
  · have eq : D.deg i + D.deg j = D.deg k := by
      by_contra h
      simp [Weight.tab, h] at hne
    change D.degree (D.high i) + D.degree (D.high j) = D.degree (D.high k) ∧
      D.weightDegree (D.high i) + D.weightDegree (D.high j) = D.weightDegree (D.high k)
    simp [← mul_add, eq]

theorem entry (x y : D.Weight) {c : ℝ} (hc : 0 < c) (i j k : D.Slots)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ hr : 0 < r,
      |(D.extendW x y hc r hr).tab i j k - D.block x.tab y.tab i j k| ≤ η := by
  by_cases eq : D.degree i + D.degree j = D.degree k
  · rcases D.gap eq with ⟨i', j', k', rfl, rfl, rfl⟩ | ⟨i', j', k', rfl, rfl, rfl⟩ | gap
    · apply Eventually.of_forall
      intro r hr
      have e : D.deg i' + D.deg j' = D.deg k' := by simpa using eq
      rw [extendW, (D.axes x y hc).ratio D.weightDegree (D.low i') (D.low j') (D.low k') eq (by simp), weight_low, weight_low, weight_low]
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one, Weight.tab, ite_eq_left
        (show D.next.deg (D.low i') + D.next.deg (D.low j') = D.next.deg (D.low k') from eq)]
      change |x k' / (x i' * x j') - x.tab i' j' k'| ≤ η
      simpa [Weight.tab, e] using hη.le
    · apply Eventually.of_forall
      intro r hr
      have e : D.deg i' + D.deg j' = D.deg k' := by
        simp only [degree_high, ← mul_add] at eq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D.d+1) eq
      have same : D.weightDegree (D.high i') + D.weightDegree (D.high j') =
          D.weightDegree (D.high k') := by simp [← mul_add, e]
      rw [extendW, (D.axes x y hc).ratio D.weightDegree (D.high i') (D.high j') (D.high k') eq same.le, same, Nat.sub_self, pow_zero, mul_one]
      rw [Weight.tab, ite_eq_left (show D.next.deg (D.high i') + D.next.deg (D.high j') =
        D.next.deg (D.high k') from eq)]
      change |y k' / (y i' * y j') - y.tab i' j' k'| ≤ η
      simpa [Weight.tab, e] using hη.le
    · have z : D.block x.tab y.tab i j k = 0 :=
        by_contra fun h => gap.ne (D.support x y i j k h).2
      simp only [z, sub_zero]
      exact (D.axes x y hc).suppress _ i j k eq gap hη
  · have z : D.block x.tab y.tab i j k = 0 :=
      by_contra fun h => eq (D.support x y i j k h).1
    have ne : ¬ D.next.deg i + D.next.deg j = D.next.deg k := eq
    exact Eventually.of_forall fun r hr => by simpa [Weight.tab, ne, z] using hη.le


theorem close (x y : D.Weight) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ hr : 0 < r, ∀ z h : D.next.V,
      ‖(D.extendW x y hc r hr).M z h - Table.mul (D.block x.tab y.tab) z h‖ ≤
        δ * ‖z‖ * ‖h‖ := by
  obtain ⟨η, hη, bound⟩ := Table.tolerance D.Slots hδ
  have all : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i j k : D.Slots, ∀ hr : 0 < r,
      |(D.extendW x y hc r hr).tab i j k - D.block x.tab y.tab i j k| ≤ η :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      D.entry x y hc i j k hη
  filter_upwards [all] with r hrs
  exact fun hr => bound _ _ fun i j k => hrs i j k hr

theorem choose_positive {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (0 : ℝ), P r) :
    ∃ r, 0 < r ∧ P r := by
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (pos.and (h.filter_mono nhdsWithin_le_nhds)).exists

namespace Weight
variable {D : Layout}

def Cheaper (v w : D.Weight) : Prop := ∀ i, v i ≤ w i / 2

def Bounded (w : D.Weight) (c : ℝ) : Prop :=
  ∀ x y, ‖w.M x y‖ ≤ c * ‖x‖ * ‖y‖

/-- The third norm. In degree j its weight is u^(2j-1). Every
nonzero normalized coefficient of the product is u. -/
theorem third (w : D.Weight) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : D.Weight, v.Cheaper w ∧ v.Bounded δ := by
  let one : D.Weight := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  let l := fun i => 2 * D.deg i - 1
  have lp (i : D.ι) : 0 < l i := by unfold l; have := D.pos i; omega
  have small (i : D.ι) : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ hu : 0 < u,
      one.scaled l u hu i ≤ w i / 2 := by
    have lim : Tendsto (fun u : ℝ => u ^ l i) (𝓝 0) (𝓝 0) := by
      simpa only [zero_pow (lp i).ne'] using
        (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow (l i)
    filter_upwards [lim.eventually (eventually_le_nhds (half_pos (w.pos i)))] with u hu
    intro pos
    change 1 * u ^ l i ≤ w i / 2
    rw [one_mul]
    exact hu
  obtain ⟨η, hη, bound⟩ := Table.tolerance D.ι hδ
  have entry' (i j k : D.ι) : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ hu : 0 < u,
      |(one.scaled l u hu).tab i j k| ≤ η := by
    by_cases h : D.deg i + D.deg j = D.deg k
    · exact one.suppress l i j k h (by
        have := D.pos i
        have := D.pos j
        dsimp [l]; omega) hη
    exact Eventually.of_forall fun u hu => by simpa [tab, h] using hη.le
  obtain ⟨r, hr, price, err⟩ := choose_positive ((eventually_all.mpr small).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (entry' i j)))
  refine ⟨one.scaled l r hr, fun i => price i hr, fun x y => ?_⟩
  have h := bound (one.scaled l r hr).tab 0
    (fun i j k => by simpa using err i j k hr) x y
  simpa only [M, Table.zero, sub_zero] using h

end Weight
end EideticIdeal.Layout

