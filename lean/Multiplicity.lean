import Mathlib.Basic.Denumerable
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Countable.Basic

/-!
# Reordering a sequence with repetitions

A finite multiplicity n is encoded by n+1. The value 0 denotes countably
infinite multiplicity. Equality of all multiplicities is equivalent to a
single permutation matching the sequences. Infinite repetition converts
equality of ranges into exactly this permutation relation.
-/

namespace Rows

variable {A : Type}

abbrev Fiber (s : ℕ → A) (b : A) := {i // s i = b}

/-- Natural codes for the finite cardinals and one infinite value. -/
noncomputable def count (s : ℕ → A) (b : A) : ℕ := by
  classical
  exact if h : Finite (Fiber s b) then @Fintype.card _ (@Fintype.ofFinite _ h) + 1 else 0

def Hits (s : ℕ → A) (b : A) (n : ℕ) : Prop :=
  ∃ p : Fin n → ℕ, Function.Injective p ∧ ∀ i, s (p i) = b

theorem hits_iff {s : ℕ → A} {b : A} {n : ℕ} :
    Hits s b n ↔ Nonempty (Fin n ↪ Fiber s b) := by
  constructor
  · rintro ⟨p,h,k⟩
    exact ⟨⟨fun i => ⟨p i,k i⟩,fun _ _ j => h (congrArg Subtype.val j)⟩⟩
  · rintro ⟨p⟩
    exact ⟨fun i => (p i).1,fun _ _ j => p.injective (Subtype.ext j),fun i => (p i).2⟩

theorem infinite_count {s : ℕ → A} {b : A} (h : Infinite (Fiber s b)) : count s b = 0 := by
  classical
  unfold count
  exact dite_eq_right (fun k => by let _ := k; exact h.false)

theorem finite_count {s : ℕ → A} {b : A} [f : Fintype (Fiber s b)] :
    count s b = Fintype.card (Fiber s b) + 1 := by
  classical
  unfold count
  rw [dite_eq_left (inferInstance : Finite (Fiber s b))]
  rw [Subsingleton.elim (Fintype.ofFinite (Fiber s b)) f]

theorem hits_count {s : ℕ → A} {b : A} {n : ℕ} :
    Hits s b n ↔ count s b = 0 ∨ n < count s b := by
  rw [hits_iff]
  by_cases h : Finite (Fiber s b)
  · let _ := Fintype.ofFinite (Fiber s b)
    rw [finite_count]
    constructor
    · rintro ⟨p⟩
      have i := Fintype.card_le_of_injective p p.injective
      rw [Fintype.card_fin] at i
      exact Or.inr (Nat.lt_succ_of_le i)
    · intro k
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin]
      omega
  · have hi : Infinite (Fiber s b) := ⟨h⟩
    exact iff_of_true ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩ (Or.inl (infinite_count hi))

theorem count_eq_hits {s t : ℕ → A} {b c : A} :
    count s b = count t c ↔ ∀ n, Hits s b n ↔ Hits t c n := by
  constructor
  · intro eq n
    rw [hits_count,hits_count,eq]
  · intro h
    have k := h (count t c)
    have j := h (count s b)
    rw [hits_count,hits_count] at k j
    omega

theorem fiber_equiv {s t : ℕ → A} {b : A} (h : count s b = count t b) :
    Nonempty (Fiber s b ≃ Fiber t b) := by
  classical
  by_cases i : Finite (Fiber s b)
  · let _ := Fintype.ofFinite (Fiber s b)
    rw [finite_count] at h
    by_cases j : Finite (Fiber t b)
    · let _ := Fintype.ofFinite (Fiber t b)
      rw [finite_count] at h
      exact ⟨Fintype.equivOfCardEq (Nat.succ.inj h)⟩
    · rw [infinite_count ⟨j⟩] at h
      omega
  · have hi : Infinite (Fiber s b) := ⟨i⟩
    rw [infinite_count hi] at h
    have hj : Infinite (Fiber t b) := by
      refine ⟨fun k => ?_⟩
      let _ := Fintype.ofFinite (Fiber t b)
      rw [finite_count] at h
      omega
    let _ := Encodable.ofCountable (Fiber s b)
    let _ := Encodable.ofCountable (Fiber t b)
    let _ := Denumerable.ofEncodableOfInfinite (Fiber s b)
    let _ := Denumerable.ofEncodableOfInfinite (Fiber t b)
    exact ⟨(Denumerable.eqv _).trans (Denumerable.eqv _).symm⟩

def Matches (s t : ℕ → A) : Prop := ∃ p : Equiv.Perm ℕ, ∀ i, s i = t (p i)

theorem Matches.range {s t : ℕ → A} (h : Matches s t) :
    Set.range s = Set.range t := by
  obtain ⟨p,a⟩ := h
  ext b
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p i,(a i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨p.symm i,(a _).trans (congrArg t (p.apply_symm_apply _))⟩

theorem match_iff_count {s t : ℕ → A} :
    Matches s t ↔ count s = count t := by
  constructor
  · rintro ⟨p,a⟩
    funext b
    apply count_eq_hits.mpr
    intro n
    constructor
    · rintro ⟨f,h,k⟩
      exact ⟨p ∘ f,p.injective.comp h,fun i => (a (f i)).symm.trans (k i)⟩
    · rintro ⟨f,h,k⟩
      refine ⟨p.symm ∘ f,p.symm.injective.comp h,?_⟩
      intro i
      rw [Function.comp_apply,a,Equiv.apply_symm_apply,k]
  · intro eq
    let tmap (b : A) := Classical.choice (fiber_equiv (congrFun eq b))
    let m := (Equiv.sigmaFiberEquiv s).symm.trans
      ((Equiv.sigmaCongrRight tmap).trans (Equiv.sigmaFiberEquiv t))
    exact ⟨m,fun i => ((tmap (s i)) ⟨i,rfl⟩).2.symm⟩

def copies (s : ℕ → A) : ℕ → A := fun j => s (Nat.unpair j).1

theorem copies_range (s : ℕ → A) : Set.range (copies s) = Set.range s := by
  ext b
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(Nat.unpair i).1,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨Nat.pair i 0,by simp [copies]⟩

theorem copies_hits {s : ℕ → A} {b : A} {n : ℕ} :
    Hits (copies s) b (n+1) ↔ b ∈ Set.range s := by
  constructor
  · rintro ⟨p,_,k⟩
    exact ⟨(Nat.unpair (p 0)).1,k 0⟩
  · rintro ⟨i,rfl⟩
    refine ⟨fun j => Nat.pair i j.val,?_,fun j => by simp [copies]⟩
    exact fun _ _ q => Fin.ext (Nat.pair_eq_pair.mp q).2

theorem copies_match {s t : ℕ → A} :
    Matches (copies s) (copies t) ↔ Set.range s = Set.range t := by
  constructor
  · intro h
    simpa only [copies_range] using h.range
  · intro h
    apply match_iff_count.mpr
    funext a
    apply count_eq_hits.mpr
    intro n
    cases n with
    | zero =>
      exact iff_of_true ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
        ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ k => rw [copies_hits,copies_hits,h]

end Rows

#print axioms Rows.hits_iff
#print axioms Rows.infinite_count
#print axioms Rows.finite_count
#print axioms Rows.hits_count
#print axioms Rows.count_eq_hits
#print axioms Rows.fiber_equiv
#print axioms Rows.Matches.range
#print axioms Rows.match_iff_count
#print axioms Rows.copies_range
#print axioms Rows.copies_hits
#print axioms Rows.copies_match
