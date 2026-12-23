import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step and the order of choices

The ambient spaces are genuine finite complex sup spaces. The second
norm is used here only as a positive detector. Write P for the plus
projection, L for the other coordinate (priced in the weaker norm).
The local error is charged to the *drop* of the remaining allowance.
The inverse estimate at stage n+1 uses only the allowance still left.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace EideticIdeal

structure Stage where
  ι : Type
  finite : Fintype ι
  M : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] (ι → ℂ)
  bounded : ∀ x y, ‖M x y‖ ≤ ‖x‖ * ‖y‖
  comm : ∀ x y, M x y = M y x
  assoc : ∀ x y z, M (M x y) z = M x (M y z)
  q : (ι → ℂ) → ℝ
  separates : ∀ x, x ≠ 0 → 0 < q x

attribute [instance] Stage.finite
abbrev Stage.V (s : Stage) := s.ι → ℂ

structure Step (s t : Stage) (δ : ℝ) where
  J : s.V →L[ℂ] t.V
  U : s.V →L[ℂ] t.V
  P : t.V →L[ℂ] s.V
  L : t.V →L[ℂ] s.V
  J_iso : ∀ x, ‖J x‖ = ‖x‖
  U_iso : ∀ x, ‖U x‖ = ‖x‖
  P_contr : ∀ z, ‖P z‖ ≤ ‖z‖
  L_contr : ∀ z, ‖L z‖ ≤ ‖z‖
  retract : ∀ x, P (J x) = x
  see : ∀ x, ‖L (J x)‖ = s.q x
  persist : ∀ z, s.q (P z) ≤ t.q z
  apart : ∀ x y, ‖J x - U y‖ ≤ max (‖x‖ / 2) ‖x - y‖
  diag : ∀ x y, ‖t.M (J x) (J y) - J (s.M x y)‖ ≤ δ * ‖x‖ * ‖y‖
  push : ∀ z y, ‖t.M z (U y) - U (s.M (P z) y)‖ ≤ δ * ‖z‖ * ‖y‖
  reach : ∀ z, L z ≠ 0 → ∀ b, ∃ h, t.M z h = U b
  grows : Fintype.card s.ι < Fintype.card t.ι

structure Tower where
  S : ℕ → Stage
  r : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ r n
  drops : ∀ n, r (n+1) ≤ r n
  small : Tendsto r atTop (𝓝 0)
  e : ∀ n, Step (S n) (S (n+1)) (r n - r (n+1))
  price : ∀ n (z : (S (n+1)).V) (b : (S n).V),
    ‖z‖ ≤ 1 → 1 / ((n : ℝ) + 1) ≤ ‖(e n).L z‖ → ‖b‖ ≤ 1 →
    ∃ h, ‖(S (n+1)).M z h - (e n).U b‖ ≤ 1/16 ∧ r (n+1) * ‖h‖ ≤ 1/16

end EideticIdeal

