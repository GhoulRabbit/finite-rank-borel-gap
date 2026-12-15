import Families

/-!
# Realizations of the abstract hypotheses

For every positive block size r and every threshold n at least two,
the combinatorial hypotheses have a concrete example. The examples
also realize both visible-data interfaces. They are examples of the
abstract relations, with no elementary-model existence claim.
-/

namespace Rows

open Finset

namespace Example

variable {r : ℕ}

def admissible (n : ℕ) (X : Finset (Vertex r)) : Prop :=
  ∀ j I, bundle r j I ⊆ X → I.card < n

def external (j : ℕ) (X : Finset (Vertex r)) : Prop :=
  ∀ i, ¬block r j i ⊆ X

def separate (X Y : Finset (Vertex r)) : Prop := ∀ j,
  (∀ i, block r j i ⊆ X ∪ Y → block r j i ⊆ X) ∨
  (∀ i, block r j i ⊆ X ∪ Y → block r j i ⊆ Y)

def over (j : ℕ) (X Y : Finset (Vertex r)) : Prop :=
  (∀ u ∈ X, u.1 = j) ∧ (∀ u ∈ X, ∀ v ∈ Y, u.2.1 ≠ v.2.1)

theorem separate_union {n : ℕ} {X Y : Finset (Vertex r)}
    (x : admissible n X) (y : admissible n Y) (s : separate X Y) :
    admissible n (X ∪ Y) := by
  intro j I h
  rcases s j with a|b
  · apply x j I
    intro u hu
    obtain ⟨i,iI,hi⟩ := mem_biUnion.mp hu
    exact a i ((block_subset iI).trans h) hi
  · apply y j I
    intro u hu
    obtain ⟨i,iI,hi⟩ := mem_biUnion.mp hu
    exact b i ((block_subset iI).trans h) hi

theorem descent {j : ℕ} {X Y : Finset (Vertex r)} (a : external j X)
    (b : over j X Y) : separate X Y := by
  intro l
  right
  intro i h u hu
  rcases mem_union.mp (h hu) with x|y
  · have p := mem_block.mp hu
    have z : l = j := p.1.symm.trans (b.1 u x)
    subst l
    exfalso
    apply a i
    intro v hv
    rcases mem_union.mp (h hv) with t|t
    · exact t
    · exact (b.2 u x v t (p.2.trans (mem_block.mp hv).2.symm)).elim
  · exact y

theorem rows_apart (j : ℕ) (X Y : Finset (Vertex r))
    (a : ∀ u ∈ X, u.1 = j) (b : ∀ v ∈ Y, v.1 ≠ j) : separate X Y := by
  intro l
  by_cases e : l = j
  · left
    intro i h u hu
    exact (mem_union.mp (h hu)).resolve_right
      (fun y => b _ y ((mem_block.mp hu).1.trans e))
  · right
    intro i h u hu
    exact (mem_union.mp (h hu)).resolve_left
      (fun x => e ((mem_block.mp hu).1.symm.trans (a _ x)))

variable [NeZero r]

theorem bound {n : ℕ} (j : ℕ) (I : Finset ℕ) (X : ℕ → Finset (Vertex r))
    (dis : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (X i) (X k))
    (hi : admissible n (I.biUnion X)) (f : ∀ i ∈ I, ¬external j (X i)) :
    I.card ≤ n - 1 := by
  have ex (i) : ∃ b, i ∈ I → block r j b ⊆ X i := by
    by_cases k : i ∈ I
    · obtain ⟨b,h⟩ := not_forall.mp (f i k)
      exact ⟨b,fun _ => not_not.mp h⟩
    · exact ⟨0,fun h => (k h).elim⟩
  choose w hw using ex
  have inj : Set.InjOn w ↑I := by
    intro i a l b eq
    by_contra ne
    have u : (j,w i,(0 : Fin r)) ∈ X i := hw i a (by simp)
    have v : (j,w i,(0 : Fin r)) ∈ X l := hw l b (by simp [eq])
    exact disjoint_left.mp (dis i a l b ne) u v
  have sub : bundle r j (I.image w) ⊆ I.biUnion X := by
    intro u hu
    obtain ⟨d,hd,k⟩ := mem_biUnion.mp hu
    obtain ⟨i,a,rfl⟩ := mem_image.mp hd
    exact mem_biUnion.mpr ⟨i,a,hw i a k⟩
  have h := hi _ _ sub
  rw [card_image_iff.mpr inj] at h
  omega

theorem small {n j : ℕ} {I : Finset ℕ} (h : I.card < n) :
    admissible n (bundle r j I) := by
  intro l J t
  have k : J ⊆ I := by
    intro i a
    have p : (l,i,(0 : Fin r)) ∈ bundle r l J := mem_bundle.mpr ⟨rfl,a⟩
    exact (mem_bundle.mp (t p)).2
  exact lt_of_le_of_lt (card_le_card k) h

def geometry (r n : ℕ) [NeZero r] (hn : 2 ≤ n) : Geometry r where
  ind := admissible n
  apart := separate
  above := over
  free := external
  hereditary h i := fun j I t => i j I (t.trans h)
  join := separate_union
  descend := descent
  weight := n-1
  bound := bound
  rows := rows_apart
  blocks j i X Y a b := by
    refine ⟨fun _ h => (mem_block.mp (a h)).1,?_⟩
    intro u h v k eq
    exact (b _ k).2 (eq.symm.trans (mem_block.mp (a h)).2)
  orbit j k I J eq h := small (eq ▸ h j I Subset.rfl)
  single j i := by
    have eq : block r j i = bundle r j {i} := by ext u; simp
    rw [eq]
    apply small
    rw [card_singleton]
    exact hn
  forks j i := fun f => f i Subset.rfl
  proper j i X h := by
    intro k sub
    have hw : (j,k,(0 : Fin r)) ∈ X := sub (by simp)
    have z : k = i := (mem_block.mp (h.1 hw)).2
    subst k
    exact h.2 sub

theorem geometry_threshold (n : ℕ) (hn : 2 ≤ n) :
    (geometry r n hn).threshold = n := by
  let G := geometry r n hn
  have a : G.threshold ≤ n - 1 + 1 := G.threshold_bounds.2
  have b : n ≤ G.threshold := by
    by_contra! k
    exact G.threshold_bad (small (by rwa [card_range]))
  change G.threshold = n
  omega

def colors (G : Geometry r) : View (G.Colored (A:=ℕ)) where
  Point _ := Vertex r
  labels x u := {x u}
  present x u := ⟨x u,rfl⟩
  independent _ := G.ind
  transport _ _ k := by
    obtain ⟨p,h,c⟩ := k
    exact ⟨p,fun u => congrArg (fun n : ℕ => ({n} : Set ℕ)) (c u),h⟩

def filling (G : Geometry r) : Filling (colors G) G where
  h := fun _ => 0
  make := id
  measurable := measurable_id
  mark := ⟨fun _ => Function.Embedding.refl _,fun _ u _ _ => ⟨u,rfl⟩⟩
  points a S := by
    change G.ind (S.map (Function.Embedding.refl _)) ↔ G.ind S
    simp
  labels a u := by
    change ({a u} : Set ℕ) = {0 + a u}
    rw [Nat.zero_add]
  lift a b p q k := ⟨_,G.preserves_rearrange p q (fun _ _ => Equiv.refl _),k⟩

def points : View PointSame where
  Point _ := ℕ
  labels x j := Set.range (x j)
  present x j := ⟨x j 0,0,rfl⟩
  independent _ _ := True
  transport _ _ h := by
    obtain ⟨p,c⟩ := h
    exact ⟨p,c,fun _ => Iff.rfl⟩

def pointMark : Marking points id ℕ :=
  ⟨fun _ => Function.Embedding.refl _,fun _ j _ _ => ⟨j,rfl⟩⟩

theorem point_witness :
    Reduces Jump PointSame (id ∘ pointIncr (fun _ => 0)) := by
  apply point_reduction _ _ pointMark measurable_id
  · intro a j
    change Set.range (a j) = Set.range (fun i => 0 + a j i)
    simp
  · intro a b p k
    exact ⟨p,fun j => congrArg Set.range (k j)⟩

end Example

end Rows

#print axioms Rows.Example.separate_union
#print axioms Rows.Example.descent
#print axioms Rows.Example.rows_apart
#print axioms Rows.Example.bound
#print axioms Rows.Example.small
#print axioms Rows.Example.geometry_threshold
#print axioms Rows.Example.point_witness
