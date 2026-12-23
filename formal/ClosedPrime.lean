import DenseThreads
import EideticRadical

/- From the nonunital existence theorem to the precise accessibility test.
   The norm used on the unitization is the sum norm. -/
set_option autoImplicit false
noncomputable section
open WithLp

namespace ClosedPrime

/-- Every strictly larger closed ideal contains the same fixed nonzero element. -/
def InaccessibleZero (B : Type) [NormedCommRing B] : Prop :=
  IsClosed ((⊥ : Ideal B) : Set B) ∧ (⊥ : Ideal B).IsPrime ∧
  ¬ (⊥ : Ideal B).IsMaximal ∧
  ∃ x : B, x ≠ 0 ∧ ∀ I : Ideal B, I ≠ ⊥ → IsClosed (I : Set B) → x ∈ I

/-- The minimal nonzero closed ideal is also a maximal ideal. -/
def Middle (B : Type) [NormedCommRing B] : Prop :=
  ∃ K : Ideal B, K ≠ ⊥ ∧ K.IsMaximal ∧ IsClosed (K : Set B) ∧
    ∀ I : Ideal B, I ≠ ⊥ → IsClosed (I : Set B) → K ≤ I

/-- Even a sequence of algebraic principal ideals has nonzero intersection. -/
def CommonMultiples (B : Type) [CommRing B] : Prop :=
  ∀ v : ℕ → B, (∀ n, v n ≠ 0) → ∃ w, w ≠ 0 ∧ ∀ n, v n ∣ w

section
variable {A : Type} [NonUnitalNormedCommRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The quasispectrum hypothesis makes every element outside the old space a unit. -/
lemma unitOrImage (hs : ∀ a : A, quasispectrum ℂ a = {0})
    (x : Unitization ℂ A) : IsUnit x ∨ ∃ a : A, x = a := by
  have hx := Unitization.inl_fst_add_inr_snd_eq x
  by_cases h : x.fst = 0
  · right
    exact ⟨x.snd, by simpa [h] using hx.symm⟩
  left
  have hn : x.fst ∉ spectrum ℂ ((↑(-x.snd) : Unitization ℂ A)) := by
    rw [← Unitization.quasispectrum_eq_spectrum_inr, hs]
    exact h
  have hu := spectrum.notMem_iff.mp hn
  rw [Unitization.algebraMap_eq_inl, Unitization.inr_neg, sub_neg_eq_add, hx] at hu
  exact hu

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
lemma common [CompleteSpace A] {B : Type} [NormedCommRing B] [NormedAlgebra ℂ B]
    (j : A →ₗ[ℂ] B) (ji : Function.Injective j) (jm : ∀ a b, j (a*b) = j a * j b)
    (casesB : ∀ x : B, IsUnit x ∨ ∃ a : A, x = j a)
    (dense : ∀ a : A, a ≠ 0 → DenseRange fun x => a*x)
    (a : A) (ha : a ≠ 0) : CommonMultiples B := by
  intro v hv
  have src (n : ℕ) : ∃ u : A, u ≠ 0 ∧ v n ∣ j u := by
    rcases casesB (v n) with h | ⟨u, hu⟩
    · exact ⟨a, ha, h.dvd⟩
    · exact ⟨u, fun hz => hv n (by rw [hu, hz, map_zero]), dvd_of_eq hu⟩
  choose u nz div using src
  obtain ⟨x, hx, step⟩ := dense_threads (X := A) (fun i z => u i * z)
    (fun i => continuous_const.mul continuous_id) (fun i => dense _ (nz i)) a
    (dist_pos.mpr ha)
  have nx : x 0 ≠ 0 := by
    intro h
    rw [h] at hx
    exact (lt_irrefl _ hx)
  have rel (i) : j (x i) = j (u i) * j (x (i+1)) := by
    conv => lhs; rw [step i]
    exact jm _ _
  have chain (i) : j (x i) ∣ j (x 0) := by
    induction i with
    | zero => exact dvd_refl _
    | succ i ih => exact dvd_trans ⟨j (u i), (rel i).trans (mul_comm _ _)⟩ ih
  refine ⟨j (x 0), fun h => nx (ji (h.trans (map_zero j).symm)), fun i => ?_⟩
  exact dvd_trans (div i) (dvd_trans ⟨j (x (i+1)), rel i⟩ (chain i))

end

theorem exists_with_multiples :
    ∃ (B : Type) (_r : NormedCommRing B) (_s : NormedAlgebra ℂ B),
      CompleteSpace B ∧ ¬ FiniteDimensional ℂ B ∧ IsDomain B ∧ InaccessibleZero B ∧
        Middle B ∧ CommonMultiples B := by
  obtain ⟨A, r, s, tower, comm, comp, inf, _, dense, inj, _, hs, _⟩ :=
    EideticIdeal.exists_radical_simple
  let B := WithLp 1 (Unitization ℂ A)
  let e : B ≃ₐ[ℂ] Unitization ℂ A := unitizationAlgEquiv ℂ
  let : NormedCommRing B := NormedCommRing.mk (fun x y => e.injective (by
    rw [map_mul, map_mul, mul_comm]))
  let j : A →ₗ[ℂ] B := e.symm.toLinearMap.comp (Unitization.inrHom ℂ ℂ A)
  have iso : Isometry j := unitization_isometry_inr (𝕜 := ℂ) (A := A)
  have jm (a b : A) : j (a*b) = j a * j b := by
    change e.symm (↑(a*b) : Unitization ℂ A) = e.symm ↑a * e.symm ↑b
    rw [Unitization.inr_mul, map_mul]
  have casesB (x : B) : IsUnit x ∨ ∃ a : A, x = j a := by
    rcases unitOrImage hs (e x) with hx | ⟨a, ha⟩
    · exact Or.inl ((isUnit_map_iff e x).mp hx)
    · exact Or.inr ⟨a, (e.symm_apply_eq.mpr ha.symm).symm⟩
  let : NoZeroDivisors B := ⟨by
    intro x y h
    rcases casesB x with hx | ⟨a, rfl⟩
    · exact Or.inr (hx.mul_right_eq_zero.mp h)
    rcases casesB y with hy | ⟨b, rfl⟩
    · exact Or.inl (hy.mul_left_eq_zero.mp h)
    by_cases nz : a = 0
    · exact Or.inl (by rw [nz, map_zero])
    have hb : b = 0 := inj a nz (show a*b = a*0 by
      apply iso.injective
      rw [jm, h, mul_zero, map_zero])
    exact Or.inr (by rw [hb, map_zero])⟩
  have : Nontrivial A := by
    by_contra! h
    exact inf (by infer_instance)
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have ne : j a ≠ 0 := fun h => ha (iso.injective (h.trans (map_zero j).symm))
  refine ⟨B, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro h
    exact inf (FiniteDimensional.of_injective j iso.injective)
  · exact NoZeroDivisors.to_isDomain B
  let f := (Unitization.fstHom ℂ A).comp e.toAlgHom
  let K := RingHom.ker f
  have jK (z) : j z ∈ K := by
    apply RingHom.mem_ker.mpr
    change (e (e.symm (z : Unitization ℂ A))).fst = 0
    rw [e.apply_symm_apply, Unitization.fst_inr]
  have Kj (x) (hx : x ∈ K) : ∃ z, x = j z := by
    rcases casesB x with hu | h
    · exact False.elim ((RingHom.ker_ne_top f) (K.eq_top_of_isUnit_mem hx hu))
    · exact h
  have nK : K ≠ ⊥ := by
    intro h
    have hx := jK a
    rw [h] at hx
    exact ne hx
  have mK : K.IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro z
    refine ⟨e.symm (Unitization.inl z), ?_⟩
    change (e (e.symm (Unitization.inl z))).fst = z
    rw [e.apply_symm_apply]
    rfl
  have cK : IsClosed (K : Set B) := by
    have hk : (K : Set B) = Set.range j := by
      ext x
      exact ⟨fun hx => (Kj x hx).imp fun _ h => h.symm, by rintro ⟨z, rfl⟩; exact jK z⟩
    rw [hk]
    exact iso.isClosedEmbedding.isClosed_range
  have least (I : Ideal B) (hne : I ≠ ⊥) (hc : IsClosed (I : Set B)) : K ≤ I := by
    intro x hx
    obtain ⟨z, rfl⟩ := Kj x hx
    obtain ⟨y, hy, ny⟩ := (Submodule.ne_bot_iff I).mp hne
    rcases casesB y with hu | ⟨b, rfl⟩
    · rw [I.eq_top_of_isUnit_mem hy hu]
      trivial
    have nb : b ≠ 0 := by
      intro h
      exact ny (by rw [h, map_zero])
    refine (dense b nb).induction_on (p := fun w => j w ∈ I) z
      (hc.preimage iso.continuous) ?_
    intro w
    rw [jm]
    exact I.mul_mem_right _ hy
  refine ⟨?_, ⟨K, nK, mK, cK, least⟩, common j iso.injective jm casesB dense a ha⟩
  refine ⟨?_, Ideal.isPrime_bot, ?_, j a, ne, fun I hn hc => least I hn hc (jK a)⟩
  · change IsClosed ({0} : Set B)
    exact isClosed_singleton
  · exact fun h => nK (h.eq_of_le (RingHom.ker_ne_top f) bot_le).symm

theorem exists_counterexample :
    ∃ (B : Type) (_r : NormedCommRing B) (_s : NormedAlgebra ℂ B),
      CompleteSpace B ∧ ¬ FiniteDimensional ℂ B ∧ IsDomain B ∧ InaccessibleZero B := by
  obtain ⟨B, r, s, c, i, d, h, _⟩ := exists_with_multiples
  exact ⟨B, r, s, c, i, d, h⟩

end ClosedPrime

#print axioms ClosedPrime.exists_counterexample
#print axioms ClosedPrime.exists_with_multiples
