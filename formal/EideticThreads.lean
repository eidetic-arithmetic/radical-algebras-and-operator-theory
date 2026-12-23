import EideticStage

/-!
# Assembling the space

A state is observed at each stage by a contraction. To avoid an
identification modulo null sequences we build the space directly
inside a dependent ℓ∞ product. Only the closure of the finite stages
is used, not the entire bounded inverse limit.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ENNReal
namespace EideticIdeal.Tower
variable (T : Tower)

abbrev V (n : ℕ) := (T.S n).V
abbrev Ambient := lp T.V ∞

def up {n m : ℕ} (h : n ≤ m) : T.V n →L[ℂ] T.V m :=
  Nat.leRecOn (motive := fun i => T.V n →L[ℂ] T.V i) h
    (fun {k} f => (T.e k).J.comp f) (ContinuousLinearMap.id ℂ (T.V n))

def down {n m : ℕ} (h : n ≤ m) : T.V m →L[ℂ] T.V n :=
  Nat.leRecOn (motive := fun i => T.V i →L[ℂ] T.V n) h
    (fun {k} f => f.comp (T.e k).P) (ContinuousLinearMap.id ℂ (T.V n))

@[simp] theorem up_self {n : ℕ} (x : T.V n) : T.up (le_refl n) x = x := by
  rw [up, Nat.leRecOn_self]
  rfl

@[simp] theorem down_self {n : ℕ} (x : T.V n) : T.down (le_refl n) x = x := by
  rw [down, Nat.leRecOn_self]
  rfl

theorem up_succ {n m : ℕ} (h : n ≤ m) (x : T.V n) :
    T.up (Nat.le_succ_of_le h) x = (T.e m).J (T.up h x) := by
  rw [up, Nat.leRecOn_succ h]
  rfl

theorem down_succ {n m : ℕ} (h : n ≤ m) (x : T.V (m+1)) :
    T.down (Nat.le_succ_of_le h) x = T.down h ((T.e m).P x) := by
  rw [down, Nat.leRecOn_succ h]
  rfl

theorem up_succ_left {n m : ℕ} (h : n + 1 ≤ m) (x : T.V n) :
    T.up h ((T.e n).J x) = T.up (Nat.le_of_succ_le h) x := by
  induction m, h using Nat.le_induction with
  | base => rw [up_self, up_succ T (le_refl n), up_self]
  | succ m h ih => rw [up_succ T h, up_succ T (Nat.le_of_succ_le h), ih]

theorem norm_up {n m : ℕ} (h : n ≤ m) (x : T.V n) : ‖T.up h x‖ = ‖x‖ := by
  induction m, h using Nat.le_induction with
  | base => rw [up_self]
  | succ m h ih => rw [up_succ T h, (T.e m).J_iso, ih]

theorem norm_down {n m : ℕ} (h : n ≤ m) (x : T.V m) : ‖T.down h x‖ ≤ ‖x‖ := by
  induction m, h using Nat.le_induction with
  | base => rw [down_self]
  | succ m h ih =>
    rw [down_succ T h]
    exact (ih _).trans ((T.e m).P_contr _)

def coord (n m : ℕ) : T.V n →L[ℂ] T.V m :=
  if h : n ≤ m then T.up h else T.down (Nat.le_of_not_ge h)

theorem coord_up {n m : ℕ} (h : n ≤ m) : T.coord n m = T.up h := dite_eq_left h

theorem coord_down {n m : ℕ} (h : m ≤ n) (x : T.V n) :
    T.coord n m x = T.down h x := by
  rcases eq_or_lt_of_le h with e | lt
  · subst m
    rw [coord_up T le_rfl, up_self, down_self]
  · simp [coord, lt.not_ge]

theorem norm_coord (n m : ℕ) (x : T.V n) : ‖T.coord n m x‖ ≤ ‖x‖ := by
  rcases le_total n m with h | h
  · rw [coord_up T h, norm_up]
  · rw [coord_down T h]
    apply norm_down

def place (n : ℕ) : T.V n →ₗ[ℂ] T.Ambient where
  toFun x := ⟨fun m => T.coord n m x, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨m, rfl⟩
    exact T.norm_coord n m x⟩⟩
  map_add' x y := lp.ext (funext fun m => map_add (T.coord n m) x y)
  map_smul' c x := lp.ext (funext fun m => map_smul (T.coord n m) c x)

theorem place_apply (n m : ℕ) (x : T.V n) : T.place n x m = T.coord n m x := rfl

@[simp] theorem place_self (n : ℕ) (x : T.V n) : T.place n x n = x := by
  rw [place_apply, coord_up T le_rfl, up_self]

theorem norm_place (n : ℕ) (x : T.V n) : ‖T.place n x‖ = ‖x‖ := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) fun m => T.norm_coord n m x) ?_
  simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (T.place n x) n

theorem place_step (n : ℕ) (x : T.V n) : T.place (n+1) ((T.e n).J x) = T.place n x := by
  apply lp.ext
  funext m
  rw [place_apply, place_apply]
  rcases le_or_gt (n+1) m with h | h
  · rw [coord_up T h, coord_up T (Nat.le_of_succ_le h), up_succ_left]
  · have hm : m ≤ n := Nat.le_of_lt_succ h
    rw [coord_down T h.le, coord_down T hm, down_succ T hm, (T.e n).retract]

theorem place_up {n m : ℕ} (h : n ≤ m) (x : T.V n) : T.place m (T.up h x) = T.place n x := by
  induction m, h using Nat.le_induction with
  | base => rw [up_self]
  | succ m h ih => rw [up_succ T h, place_step, ih]


/-- Eventually the later states are entirely accounted for by the given coordinate. -/
def finitePart : Submodule ℂ T.Ambient where
  carrier := {x | ∀ᶠ n in atTop, T.place n (x n) = x}
  zero_mem' := Eventually.of_forall fun n => map_zero (T.place n)
  add_mem' := by
    intro x y hx hy
    filter_upwards [show ∀ᶠ n in atTop, T.place n (x n) = x from hx,
      show ∀ᶠ n in atTop, T.place n (y n) = y from hy] with n ax ay
    change T.place n (x n + y n) = x + y
    rw [map_add, ax, ay]
  smul_mem' := by
    intro a x hx
    filter_upwards [show ∀ᶠ n in atTop, T.place n (x n) = x from hx] with n ax
    change T.place n (a • x n) = a • x
    rw [map_smul, ax]

theorem place_finite (n : ℕ) (x : T.V n) : T.place n x ∈ T.finitePart := by
  change ∀ᶠ m in atTop, T.place m (T.place n x m) = T.place n x
  filter_upwards [eventually_ge_atTop n] with m h
  rw [place_apply, coord_up T h, place_up]

def space : Submodule ℂ T.Ambient := T.finitePart.topologicalClosure
abbrev X := ↥T.space

instance : CompleteSpace T.X := by
  have : IsClosed (T.space : Set T.Ambient) := T.finitePart.isClosed_topologicalClosure
  exact IsClosed.completeSpace_coe (s := (T.space : Set T.Ambient))

def incl (n : ℕ) : T.V n →ₗ[ℂ] T.X :=
  (T.place n).codRestrict T.space (fun x =>
    T.finitePart.le_topologicalClosure (T.place_finite n x))

def proj (n : ℕ) : T.X →ₗ[ℂ] T.V n where
  toFun x := x.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem incl_norm (n : ℕ) (x : T.V n) : ‖T.incl n x‖ = ‖x‖ := T.norm_place n x

theorem proj_norm (n : ℕ) (x : T.X) : ‖T.proj n x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n

@[simp] theorem proj_incl (n : ℕ) (x : T.V n) : T.proj n (T.incl n x) = x := T.place_self n x

theorem incl_step (n : ℕ) (x : T.V n) : T.incl (n+1) ((T.e n).J x) = T.incl n x :=
  Subtype.ext (T.place_step n x)

theorem incl_up {n m : ℕ} (h : n ≤ m) (x : T.V n) : T.incl m (T.up h x) = T.incl n x :=
  Subtype.ext (T.place_up h x)

theorem proj_later {n m : ℕ} (h : n ≤ m) (x : T.V n) :
    T.proj m (T.incl n x) = T.up h x := by
  rw [← T.incl_up h, proj_incl]

theorem approximate (x : T.X) :
    Tendsto (fun n => T.incl n (T.proj n x)) atTop (𝓝 x) := by
  have hx : x.val ∈ closure (T.finitePart : Set T.Ambient) := x.property
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (show ∀ᶠ n in atTop, T.place n (y n) = y from hy)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm] at near
  change dist (T.place n (x.val n)) x.val < ε
  refine lt_of_le_of_lt (dist_triangle _ y _) ?_
  have pr : dist (T.place n (x.val n)) y ≤ dist y x.val := by
    conv_lhs => rhs; rw [← hN n hn]
    rw [dist_eq_norm, ← map_sub, norm_place, dist_comm, dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x.val - y) n
  linarith

theorem down_succ_left {n m : ℕ} (h : n + 1 ≤ m) (x : T.V m) :
    (T.e n).P (T.down h x) = T.down (Nat.le_of_succ_le h) x := by
  induction m, h using Nat.le_induction with
  | base => rw [down_self, down_succ T (le_refl n), down_self]
  | succ m h ih => rw [down_succ T h, down_succ T (Nat.le_of_succ_le h), ih]

theorem coherent (n : ℕ) (x : T.X) : (T.e n).P (T.proj (n+1) x) = T.proj n x := by
  have hx : x.val ∈ closure (T.finitePart : Set T.Ambient) := x.property
  have ce (i : ℕ) : Continuous (fun v : T.Ambient => v i) :=
    (lp.lipschitzWith_one_eval (E := T.V) ∞ i).continuous
  let A := {v : T.Ambient | (T.e n).P (v (n+1)) = v n}
  have closed : IsClosed A :=
    isClosed_eq ((T.e n).P.continuous.comp (ce (n+1))) (ce n)
  suffices T.finitePart.carrier ⊆ A from closure_minimal this closed hx
  intro y hy
  have eq : ∀ᶠ m in atTop, T.place m (y m) = y := hy
  obtain ⟨m, hm, he⟩ := ((eventually_ge_atTop (n+1)).and eq).exists
  change (T.e n).P (y (n+1)) = y n
  rw [← he, place_apply, place_apply, coord_down T hm, coord_down T (Nat.le_of_succ_le hm),
    down_succ_left]


/-- The data needed from the completed space, abstracted from the construction. -/
structure Frame (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  i : ∀ n, T.V n →ₗ[ℂ] Y
  p : ∀ n, Y →ₗ[ℂ] T.V n
  iso : ∀ n x, ‖i n x‖ = ‖x‖
  contr : ∀ n x, ‖p n x‖ ≤ ‖x‖
  retract : ∀ n x, p n (i n x) = x
  step : ∀ n x, i (n+1) ((T.e n).J x) = i n x
  consistent : ∀ n x, (T.e n).P (p (n+1) x) = p n x
  converges : ∀ x, Tendsto (fun n => i n (p n x)) atTop (𝓝 x)

def frame : T.Frame T.X where
  i := T.incl
  p := T.proj
  iso := T.incl_norm
  contr := T.proj_norm
  retract := T.proj_incl
  step := T.incl_step
  consistent := T.coherent
  converges := T.approximate

end EideticIdeal.Tower

