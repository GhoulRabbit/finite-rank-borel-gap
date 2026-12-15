import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-!
# Independent rows of indiscernible blocks

A vertex is a marked point. Its three indices are the row, the block
inside the row and the position inside that block. The predicates in
Geometry are the finite instances of independence used in Section 4.
No assumption describes circuits, their size, their components or the
recoverability of the labels.
-/

namespace Rows

open Finset

abbrev Vertex (r : ℕ) := ℕ × ℕ × Fin r

variable {r : ℕ}

/-- All marked points in one block of a fixed row. -/
def block (r j i : ℕ) : Finset (Vertex r) := {j} ×ˢ ({i} ×ˢ univ)

/-- The union of the blocks indexed by I in row j. -/
def bundle (r j : ℕ) (I : Finset ℕ) : Finset (Vertex r) := I.biUnion (block r j)

@[simp]
theorem mem_block {u : Vertex r} {j i : ℕ} :
    u ∈ block r j i ↔ u.1 = j ∧ u.2.1 = i := by
  rcases u with ⟨a,b,c⟩
  simp [block, eq_comm, and_comm]

@[simp]
theorem mem_bundle {u : Vertex r} {j : ℕ} {I : Finset ℕ} :
    u ∈ bundle r j I ↔ u.1 = j ∧ u.2.1 ∈ I := by
  simp [bundle, and_left_comm, and_assoc, and_comm]

theorem block_disjoint {j i k : ℕ} (h : i ≠ k) :
    Disjoint (block r j i) (block r j k) := by
  rw [disjoint_left]
  intro u a b
  exact h ((mem_block.mp a).2.symm.trans (mem_block.mp b).2)

theorem block_subset {j i : ℕ} {I : Finset ℕ} (h : i ∈ I) :
    block r j i ⊆ bundle r j I := by
  intro u a
  exact mem_bundle.mpr ⟨(mem_block.mp a).1,(mem_block.mp a).2.symm ▸ h⟩

/-- Read 'ind X' as independence of the family of marked tuples over
the common base C. Read 'apart X Y' over C, 'above j X Y' over the
additional root of row j, and 'free j X' as independence of X from
that root over C. The weight bound is stated for arbitrary finite
disjoint subfamilies, before the blocks have been chosen. -/
structure Geometry (r : ℕ) where
  ind : Finset (Vertex r) → Prop
  apart : Finset (Vertex r) → Finset (Vertex r) → Prop
  above : ℕ → Finset (Vertex r) → Finset (Vertex r) → Prop
  free : ℕ → Finset (Vertex r) → Prop
  hereditary : ∀ {A B}, A ⊆ B → ind B → ind A
  join : ∀ {A B}, ind A → ind B → apart A B → ind (A ∪ B)
  descend : ∀ {j A B}, free j A → above j A B → apart A B
  weight : ℕ
  bound : ∀ (j : ℕ) (I : Finset ℕ) (X : ℕ → Finset (Vertex r)),
    (∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (X i) (X k)) →
    ind (I.biUnion X) → (∀ i ∈ I, ¬free j (X i)) → I.card ≤ weight
  rows : ∀ j A B, (∀ u ∈ A, u.1 = j) → (∀ v ∈ B, v.1 ≠ j) → apart A B
  blocks : ∀ j i A B, A ⊆ block r j i →
    (∀ v ∈ B, v.1 = j ∧ v.2.1 ≠ i) → above j A B
  orbit : ∀ j k I J, I.card = J.card → ind (bundle r j I) → ind (bundle r k J)
  single : ∀ j i, ind (block r j i)
  forks : ∀ j i, ¬free j (block r j i)
  proper : ∀ j i A, A ⊂ block r j i → free j A

namespace Geometry

variable (G : Geometry r)

/-- Minimal finite dependence among the marked points only. -/
def Circuit (S : Finset (Vertex r)) : Prop :=
  ¬G.ind S ∧ ∀ T, T ⊂ S → G.ind T

theorem empty : G.ind ∅ :=
  G.hereditary (empty_subset _) (G.single 0 0)

theorem circuit_nonempty {S : Finset (Vertex r)} (h : G.Circuit S) : S.Nonempty := by
  by_contra e
  exact h.1 ((not_nonempty_iff_eq_empty.mp e).symm ▸ G.empty)

theorem contains_circuit {S : Finset (Vertex r)} (h : ¬G.ind S) :
    ∃ T ⊆ S, G.Circuit T := by
  classical
  let B := S.powerset.filter (fun T => ¬G.ind T)
  have hs : S ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩
  obtain ⟨T,hT,minT⟩ := exists_min_image B Finset.card ⟨S,hs⟩
  obtain ⟨a,b⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp a
  refine ⟨T,ht,b,?_⟩
  intro U hU
  by_contra n
  have i : U ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (hU.1.trans ht),n⟩
  exact Nat.not_le.mpr (card_lt_card hU) (minT _ i)

theorem weight_bound {j : ℕ} {I : Finset ℕ} (h : G.ind (bundle r j I)) :
    I.card ≤ G.weight :=
  G.bound j I (block r j) (fun _ _ _ _ i => block_disjoint i) h
    (fun i _ => G.forks j i)

theorem has_dep : ∃ n, ¬G.ind (bundle r 0 (range n)) := by
  refine ⟨G.weight + 1,fun h => ?_⟩
  have := G.weight_bound h
  rw [card_range] at this
  omega

/-- Least number of whole blocks witnessing dependence. -/
noncomputable def threshold : ℕ := by
  classical
  exact Nat.find G.has_dep

theorem threshold_bad : ¬G.ind (bundle r 0 (range G.threshold)) := by
  classical
  exact Nat.find_spec G.has_dep

theorem threshold_le {j : ℕ} {I : Finset ℕ} (h : ¬G.ind (bundle r j I)) :
    G.threshold ≤ I.card := by
  classical
  apply Nat.find_min' G.has_dep
  exact fun a => h (G.orbit _ _ _ _ (card_range _) a)

theorem bad_at {j : ℕ} {I : Finset ℕ} (h : I.card = G.threshold) :
    ¬G.ind (bundle r j I) :=
  fun a => G.threshold_bad (G.orbit _ _ _ _ (h.trans (card_range _).symm) a)

theorem threshold_bounds : 2 ≤ G.threshold ∧ G.threshold ≤ G.weight + 1 := by
  constructor
  · by_contra! h
    apply G.threshold_bad
    apply G.hereditary _ (G.single 0 0)
    intro u hu
    obtain ⟨a,b⟩ := mem_bundle.mp hu
    exact mem_block.mpr ⟨a,by have := mem_range.mp b; omega⟩
  · have k : ¬G.ind (bundle r 0 (range (G.weight+1))) := by
      intro x
      have := G.weight_bound x
      rw [card_range] at this
      omega
    exact (G.threshold_le k).trans_eq (card_range _)

end Geometry

end Rows

#print axioms Rows.mem_block
#print axioms Rows.mem_bundle
#print axioms Rows.block_disjoint
#print axioms Rows.block_subset
#print axioms Rows.Geometry.empty
#print axioms Rows.Geometry.circuit_nonempty
#print axioms Rows.Geometry.contains_circuit
#print axioms Rows.Geometry.weight_bound
#print axioms Rows.Geometry.has_dep
#print axioms Rows.Geometry.threshold_bad
#print axioms Rows.Geometry.threshold_le
#print axioms Rows.Geometry.bad_at
#print axioms Rows.Geometry.threshold_bounds
