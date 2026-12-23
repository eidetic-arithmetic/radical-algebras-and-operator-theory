import ClosedPrime
import Mathlib.RingTheory.Ideal.Maximal

/- The chain in Case III and its countability obstruction. -/
set_option autoImplicit false
open Set
namespace ClosedPrime

section
variable {B : Type} [CommRing B]

/-- In any domain with the common multiples property, a given nonzero
    prime contains a smaller nonzero prime avoiding any one chosen element. -/
theorem below [IsDomain B] (cm : CommonMultiples B) (P : Ideal B) (hp : P.IsPrime)
    (v : B) (nv : v ≠ 0) (hv : v ∈ P) :
    ∃ Q : Ideal B, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q < P ∧ v ∉ Q := by
  obtain ⟨w, nw, hw⟩ := cm (fun n => v^(n+1)) (fun n => pow_ne_zero _ nv)
  let S : Submonoid B := {
    carrier := {z | ∃ s, s ∉ P ∧ ∃ n : ℕ, z = s * v^n}
    one_mem' := ⟨1, hp.one_notMem, 0, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, m, rfl⟩
      exact ⟨a*b, fun h => (hp.mem_or_mem h).elim ha hb, n+m,
        by rw [pow_add]; ac_rfl⟩
  }
  have sep : Disjoint ((Ideal.span {w} : Ideal B) : Set B) (S : Set B) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨s, ns, n, rfl⟩
    obtain ⟨c, hc⟩ := dvd_trans (hw n) (Ideal.mem_span_singleton.mp h)
    have hs : s = v*c := by
      apply mul_left_cancel₀ (pow_ne_zero n nv)
      rw [mul_comm _ s, hc, pow_succ, mul_assoc]
    exact ns (hs.symm ▸ P.mul_mem_right c hv)
  obtain ⟨Q, hq, hle, hdis⟩ := Ideal.exists_le_prime_disjoint _ _ sep
  have missed : v ∉ Q := fun h => Set.disjoint_left.mp hdis h
    ⟨1, hp.one_notMem, 1, by simp⟩
  have under : Q ≤ P := by
    intro s hs
    by_contra h
    exact Set.disjoint_left.mp hdis hs ⟨s, h, 0, by simp⟩
  have nonzero : Q ≠ ⊥ := by
    intro h
    have hmem : w ∈ Q := hle (Ideal.subset_span (mem_singleton w))
    rw [h] at hmem
    exact nw hmem
  exact ⟨Q, hq, nonzero, ⟨under, fun h => missed (h hv)⟩, missed⟩

lemma descent [IsDomain B] (cm : CommonMultiples B) (P : Ideal B) (hp : P.IsPrime)
    (np : P ≠ ⊥) : ∃ Q : Ideal B, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q < P := by
  obtain ⟨v, hv, nv⟩ := (Submodule.ne_bot_iff P).mp np
  obtain ⟨Q, hq, nq, lt, _⟩ := below cm P hp v nv hv
  exact ⟨Q, hq, nq, lt⟩

/-- This holds for arbitrary ideals, with no primality or chain assumption. -/
lemma countable_intersection (cm : CommonMultiples B) [Nontrivial B] (C : Set (Ideal B))
    (cnt : C.Countable) (nz : ∀ P ∈ C, P ≠ ⊥) : sInf C ≠ ⊥ := by
  rcases C.eq_empty_or_nonempty with h | h
  · rw [h, sInf_empty]
    exact top_ne_bot
  obtain ⟨g, hg⟩ := Set.Countable.exists_surjective h cnt
  choose v hv nv using fun n => (Submodule.ne_bot_iff (g n).val).mp (nz _ (g n).property)
  obtain ⟨w, nw, hw⟩ := cm v nv
  have mem : w ∈ sInf C := by
    refine Ideal.mem_sInf.mpr fun P hP => ?_
    obtain ⟨n, hn⟩ := hg ⟨P, hP⟩
    have ht : v n ∈ P := by
      have hm := hv n
      rw [hn] at hm
      exact hm
    obtain ⟨b, rfl⟩ := hw n
    exact P.mul_mem_right b ht
  intro eq
  rw [eq] at mem
  exact nw mem

theorem prime_chain [IsDomain B] (cm : CommonMultiples B) (K : Ideal B)
    (hk : K.IsPrime) (nk : K ≠ ⊥) :
    ∃ C : Set (Ideal B), C.Nonempty ∧ IsChain (· ≤ ·) C ∧ sInf C = ⊥ ∧
      ∀ P ∈ C, P.IsPrime ∧ P ≠ ⊥ ∧ P < K := by
  let U := {P : Ideal B // P.IsPrime ∧ P ≠ ⊥ ∧ P < K}
  obtain ⟨R, hR⟩ := descent cm K hk nk
  let u : U := ⟨R, hR⟩
  have sing : IsChain (· ≤ ·) ({u} : Set U) := by
    intro a ha b hb
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
    exact fun h => (h rfl).elim
  obtain ⟨M, ⟨hM, maximal⟩, incl⟩ := sing.exists_maxChain
  let C := Subtype.val '' M
  have hR' : R ∈ C := ⟨u, incl (mem_singleton _), rfl⟩
  have chain : IsChain (· ≤ ·) C := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ ne
    exact hM hp hq (fun h => ne (congrArg Subtype.val h))
  have good : ∀ P ∈ C, P.IsPrime ∧ P ≠ ⊥ ∧ P < K := by
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have hn : C.Nonempty := ⟨R, hR'⟩
  refine ⟨C, hn, chain, ?_, good⟩
  by_contra h
  have pr := Ideal.sInf_isPrime_of_isChain hn chain (fun P hp => (good P hp).1)
  obtain ⟨Q, hq, nq, lt⟩ := descent cm _ pr h
  have qK : Q < K := lt_trans lt (lt_of_le_of_lt (sInf_le hR') hR.2.2)
  let q : U := ⟨Q, hq, nq, qK⟩
  have ins : IsChain (· ≤ ·) (insert q M) := by
    apply hM.insert
    intro p hp _
    exact Or.inl (lt.le.trans (sInf_le (show p.val ∈ C from ⟨p, hp, rfl⟩)))
  have hqM : q ∈ M := by
    rw [maximal ins (Set.subset_insert _ _)]
    exact mem_insert _ _
  exact lt.not_ge (sInf_le (show Q ∈ C from ⟨q, hqM, rfl⟩))

end

def MissedChain (B : Type) [NormedCommRing B] : Prop :=
  ∃ C : Set (Ideal B), C.Nonempty ∧ IsChain (· ≤ ·) C ∧ sInf C = ⊥ ∧
    (∀ P ∈ C, P.IsPrime ∧ ¬ IsClosed (P : Set B) ∧
       ∀ I : Ideal B, IsClosed (I : Set B) → I ≤ P → I = ⊥) ∧
    ∀ D : Set (Ideal B), D ⊆ C → D.Countable → sInf D ≠ ⊥

theorem exists_missed_chain :
    ∃ (B : Type) (_r : NormedCommRing B) (_s : NormedAlgebra ℂ B),
      CompleteSpace B ∧ ¬ FiniteDimensional ℂ B ∧ IsDomain B ∧ InaccessibleZero B ∧
        Middle B ∧ CommonMultiples B ∧ MissedChain B := by
  obtain ⟨B, r, s, c, i, dom, inac, mid, cm⟩ := exists_with_multiples
  refine ⟨B, r, s, c, i, dom, inac, mid, cm, ?_⟩
  obtain ⟨K, nk, mk, _, least⟩ := mid
  obtain ⟨C, ne, chain, zero, good⟩ := prime_chain cm K mk.isPrime nk
  refine ⟨C, ne, chain, zero, ?_, ?_⟩
  · intro P hp
    obtain ⟨pr, nz, lt⟩ := good P hp
    refine ⟨pr, fun hc => lt.not_ge (least P nz hc), ?_⟩
    intro I hc belowP
    by_contra hn
    exact lt.not_ge ((least I hn hc).trans belowP)
  · exact fun D sub cnt => countable_intersection cm D cnt (fun P hp => (good P (sub hp)).2.1)

end ClosedPrime
#print axioms ClosedPrime.exists_missed_chain
