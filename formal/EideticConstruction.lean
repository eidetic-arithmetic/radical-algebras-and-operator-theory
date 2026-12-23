import EideticChoice
import EideticCoordinates
import EideticRange

/-!
# A concrete tower of truncated complex polynomial algebras

Every requested tolerance can be met. There is no hypothesis about
an inverse with prescribed norm, a compatible family of products, or
an existing infinite-dimensional simple algebra.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace EideticIdeal

structure Packet where
  D : Layout
  w : D.Weight
  v : D.Weight
  c : ℝ
  cpos : 0 < c
  room : c < 1
  cheap : v.Cheaper w
  hard : w.Bounded c
  soft : v.Bounded c

namespace Packet
variable (p : Packet)

def stage : Stage where
  ι := p.D.ι
  finite := p.D.fin
  M := p.w.M
  bounded x y := (p.hard x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) p.room.le) (norm_nonneg _))
  comm := p.w.comm
  assoc := p.w.assoc
  q x := ‖p.w.changeTo p.v x‖
  separates _ hx := p.w.faithful p.v hx

private theorem improve_bound {D : Layout} {x y : D.Weight} {w : D.next.Weight}
    {c a : ℝ} (hc : 0 < c) (hx : x.Bounded c) (hy : y.Bounded c)
    (h : ∀ z t, ‖w.M z t - Table.mul (D.block x.tab y.tab) z t‖ ≤ a * ‖z‖ * ‖t‖) :
    w.Bounded (c+a) := by
  intro z t
  refine (norm_le_norm_sub_add _ (Table.mul (D.block x.tab y.tab) z t)).trans ?_
  refine (add_le_add (h z t) (D.block_bound hc.le hx hy z t)).trans ?_
  exact le_of_eq (by ring)

theorem advance (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : Packet, Nonempty (Step p.stage q.stage δ) := by
  let a := min δ ((1-p.c)/2)
  have ha : 0 < a := lt_min hδ (half_pos (sub_pos.mpr p.room))
  have ha' : p.c + a < 1 := by
    have h : a ≤ (1-p.c)/2 := min_le_right _ _
    linarith [p.room]
  obtain ⟨u, cheap, bd⟩ := p.v.third p.cpos
  obtain ⟨r, hr, err, err'⟩ := Layout.choose_positive
    ((p.D.close p.v p.w zero_lt_one ha).and
      (p.D.close u p.v (by norm_num : (0 : ℝ) < 1/2) ha))
  let q : Packet :=
    { D := p.D.next
      w := p.D.extendW p.v p.w zero_lt_one r hr
      v := p.D.extendW u p.v (by norm_num : (0 : ℝ) < 1/2) r hr
      c := p.c+a
      cpos := add_pos p.cpos ha
      room := ha'
      cheap := Layout.compare_weights p.cheap cheap hr
      hard := improve_bound p.cpos p.soft p.hard (err hr)
      soft := improve_bound p.cpos bd p.soft (err' hr) }
  have diag (x y : p.D.V) :
      ‖q.w.M (p.D.J p.w p.v x) (p.D.J p.w p.v y) - p.D.J p.w p.v (p.w.M x y)‖ ≤
        a * ‖x‖ * ‖y‖ := by
    have h := err hr (p.D.J p.w p.v x) (p.D.J p.w p.v y)
    rw [p.D.block_diag, p.D.J_iso p.cheap, p.D.J_iso p.cheap] at h
    exact h
  have prop (z : p.D.next.V) (y : p.D.V) :
      ‖q.w.M z (p.D.U y) - p.D.U (p.w.M (p.D.P z) y)‖ ≤ a * ‖z‖ * ‖y‖ := by
    have h := err hr z (p.D.U y)
    rw [p.D.block_prop, p.D.U_iso] at h
    exact h
  let e : Step p.stage q.stage a :=
    { J := p.D.J p.w p.v
      U := p.D.U
      P := p.D.P
      L := p.D.L
      J_iso := p.D.J_iso p.cheap
      U_iso := p.D.U_iso
      P_contr := p.D.P_le
      L_contr := p.D.L_le
      retract := fun _ => rfl
      see := fun _ => rfl
      persist := Layout.persist p.w p.v u hr
      apart := p.D.apart p.cheap
      diag := diag
      push := prop
      reach := p.D.high_in_range q.w
      grows := p.D.bigger }
  exact ⟨q, ⟨e.relax (min_le_left _ _)⟩⟩

def first : Layout where
  ι := Unit
  fin := inferInstance
  d := 1
  card := Fintype.card_unit
  nonzero := Nat.one_pos
  deg _ := 1
  pos _ := Nat.one_pos
  le _ := le_rfl
  inj := fun _ _ _ => Subsingleton.elim _ _

theorem null (w : first.Weight) : w.Bounded (1/4) := by
  intro x y
  have h : w.M x y = 0 := by
    funext k
    rw [w.formula]
    have hz (i j : first.ι) : w.tab i j k = 0 := ite_eq_right (by decide : ¬ 1+1=1)
    simp [hz]
  rw [h, norm_zero]
  positivity

def start : Packet where
  D := first
  w := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  v := ⟨fun _ => 1/2, fun _ => by norm_num⟩
  c := 1/4
  cpos := by norm_num
  room := by norm_num
  cheap _ := le_rfl
  hard := null _
  soft := null _

def supply : Supply where
  A := Packet
  stage := stage
  start := start
  advance := advance

end Packet

theorem exists_transitive_product :
    ∃ (X : Type) (_g : NormedAddCommGroup X) (_s : NormedSpace ℂ X),
    CompleteSpace X ∧ ¬ FiniteDimensional ℂ X ∧
    ∃ M : X →L[ℂ] X →L[ℂ] X, ‖M‖ ≤ 1 ∧
      (∀ x y, M x y = M y x) ∧
      (∀ x y z, M (M x y) z = M x (M y z)) ∧
      (∀ x, x ≠ 0 → DenseRange (M x)) ∧
      (∀ x, x ≠ 0 → Function.Injective (M x)) ∧
      (∀ A : Set X, IsClosed A → (∀ a ∈ A, ∀ z, M a z ∈ A) →
        ∀ x ∈ A, x ≠ 0 → A = Set.univ) ∧
      (∀ f : X →L[ℂ] ℂ, (∀ x y, f (M x y) = f x * f y) → f = 0) := by
  obtain ⟨X, g, s, comp, inf, M, prop, inj, whole, rad⟩ := Packet.supply.build.realize
  exact ⟨X, g, s, comp, inf, M, prop.bounded, prop.comm, prop.assoc, prop.dense, inj, whole, rad⟩

end EideticIdeal

