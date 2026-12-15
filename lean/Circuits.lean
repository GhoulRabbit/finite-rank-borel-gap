import RowGeometry
import Mathlib.Data.Fintype.Card

/-!
# The precise circuits of the marked configuration

A minimal dependence cannot cross independent rows. Inside one row a
partly occupied block would descend from independence over its root to
independence over the common base. Thus every block in a circuit is full.
All circuits use exactly the threshold number of blocks, and each pair
of vertices in one row occurs together in a circuit.
-/

namespace Rows

open Finset

variable {r : ℕ}

theorem bundle_mono {j : ℕ} {I J : Finset ℕ} (h : I ⊆ J) :
    bundle r j I ⊆ bundle r j J := by
  intro u hu
  obtain ⟨a,b⟩ := mem_bundle.mp hu
  exact mem_bundle.mpr ⟨a,h b⟩

theorem card_bundle (r j : ℕ) (I : Finset ℕ) :
    (bundle r j I).card = I.card * r := by
  have eq : bundle r j I = ({j} ×ˢ (I ×ˢ univ)) := by
    ext u
    rw [mem_bundle,mem_product,mem_singleton,mem_product]
    simp
  rw [eq,card_product,card_product,card_singleton,one_mul,card_univ,Fintype.card_fin]

namespace Geometry

variable (G : Geometry r) {S : Finset (Vertex r)} {u v : Vertex r}

theorem no_partition (c : G.Circuit S) (p : Vertex r → Prop) [DecidablePred p]
    (hu : u ∈ S) (hu' : p u) (hv : v ∈ S) (hv' : ¬p v) :
    ¬G.apart (S.filter p) (S.filter (fun z => ¬p z)) := by
  intro h
  have a := c.2 (S.filter p) (filter_ssubset.mpr ⟨v,hv,hv'⟩)
  have b := c.2 (S.filter fun z => ¬p z) (filter_ssubset.mpr ⟨u,hu,not_not.mpr hu'⟩)
  apply c.1
  apply G.hereditary _ (G.join a b h)
  intro t ht
  by_cases k : p t
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,k⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ht,k⟩)

theorem same_row (c : G.Circuit S) (hu : u ∈ S) (hv : v ∈ S) : u.1 = v.1 := by
  by_contra ne
  apply G.no_partition c (fun t => t.1 = u.1) hu rfl hv (Ne.symm ne)
  exact G.rows u.1 _ _ (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2)

theorem whole_block (c : G.Circuit S) (hu : u ∈ S) :
    block r u.1 u.2.1 ⊆ S := by
  let p : Vertex r → Prop := fun t => t.2.1 = u.2.1
  letI : DecidablePred p := fun t => Nat.decEq t.2.1 u.2.1
  let X := block r u.1 u.2.1
  have out : ¬S ⊆ X := fun k => c.1 (G.hereditary k (G.single _ _))
  obtain ⟨v,hv,nv⟩ := not_subset.mp out
  have nv' : ¬p v := fun h => nv (mem_block.mpr ⟨G.same_row c hv hu,h⟩)
  have sub : S.filter p ⊆ X := by
    intro t ht
    obtain ⟨hs,hp⟩ := mem_filter.mp ht
    exact mem_block.mpr ⟨G.same_row c hs hu,hp⟩
  by_contra n
  have proper : S.filter p ⊂ X :=
    ⟨sub,fun k => n (k.trans (filter_subset _ _))⟩
  apply G.no_partition c p hu rfl hv nv'
  apply G.descend (G.proper _ _ _ proper)
  apply G.blocks _ _ _ _ sub
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact ⟨G.same_row c a hu,b⟩

theorem circuit_bundle (c : G.Circuit S) :
    ∃ j I, S = bundle r j I := by
  obtain ⟨u,hu⟩ := G.circuit_nonempty c
  refine ⟨u.1,S.image (fun t => t.2.1),?_⟩
  ext v
  constructor
  · intro hv
    exact mem_bundle.mpr ⟨G.same_row c hv hu,mem_image.mpr ⟨v,hv,rfl⟩⟩
  · intro hv
    obtain ⟨a,b⟩ := mem_bundle.mp hv
    obtain ⟨w,hw,k⟩ := mem_image.mp b
    exact G.whole_block c hw (mem_block.mpr ⟨a.trans (G.same_row c hu hw),k.symm⟩)

theorem contains_bundle (h : ¬G.ind S) :
    ∃ j I, I.card = G.threshold ∧ bundle r j I ⊆ S := by
  obtain ⟨T,t,c⟩ := G.contains_circuit h
  obtain ⟨j,J,rfl⟩ := G.circuit_bundle c
  have w : (∅ : Finset ℕ).card ≤ G.threshold := Nat.zero_le _
  obtain ⟨I,_,a,b⟩ := exists_subsuperset_card_eq (empty_subset J) w (G.threshold_le c.1)
  exact ⟨j,I,b,(bundle_mono a).trans t⟩

theorem ind_iff : G.ind S ↔
    ∀ j I, bundle r j I ⊆ S → I.card < G.threshold := by
  constructor
  · intro h j I hI
    by_contra! k
    have w : (∅ : Finset ℕ).card ≤ G.threshold := Nat.zero_le _
    obtain ⟨J,_,a,b⟩ := exists_subsuperset_card_eq (empty_subset I) w k
    exact G.bad_at (j:=j) b (G.hereditary ((bundle_mono a).trans hI) h)
  · intro h
    by_contra n
    obtain ⟨j,I,k,i⟩ := G.contains_bundle n
    exact Nat.lt_irrefl _ ((h j I i).trans_eq k.symm)

theorem circuit_iff :
    G.Circuit S ↔ ∃ j I, I.card = G.threshold ∧ S = bundle r j I := by
  constructor
  · intro c
    obtain ⟨j,I,k,s⟩ := G.contains_bundle c.1
    exact ⟨j,I,k,by
      by_contra h
      have p : bundle r j I ⊂ S := ⟨s,fun l => h (Subset.antisymm l s)⟩
      exact G.bad_at k (c.2 _ p)⟩
  · rintro ⟨j,I,k,rfl⟩
    refine ⟨G.bad_at k,?_⟩
    intro T t
    by_contra h
    obtain ⟨l,J,k',s⟩ := G.contains_bundle h
    have key := lt_of_le_of_lt (card_le_card s) (card_lt_card t)
    rw [card_bundle,card_bundle,k,k'] at key
    exact Nat.lt_irrefl _ key

/-- The threshold is determined by the circuits, including its exact value. -/
theorem threshold_unique [NeZero r] {n : ℕ}
    (h : ∀ T, G.Circuit T ↔ ∃ j I, I.card = n ∧ T = bundle r j I) :
    n = G.threshold := by
  have c : G.Circuit (bundle r 0 (range n)) := (h _).mpr ⟨0,_,card_range n,rfl⟩
  obtain ⟨_,_,a,b⟩ := G.circuit_iff.mp c
  have k := congrArg Finset.card b
  rw [card_bundle,card_bundle,card_range,a] at k
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne r)) k

/-- Adjacency by one circuit is already the whole row relation. -/
theorem common_circuit :
    u.1 = v.1 ↔ ∃ S, G.Circuit S ∧ u ∈ S ∧ v ∈ S := by
  constructor
  · intro h
    let A : Finset ℕ := {u.2.1,v.2.1}
    have ha : A.card ≤ 2 := by
      apply (card_insert_le _ _).trans
      rw [card_singleton]
    have sub : A ⊆ A ∪ range G.threshold := subset_union_left
    have hb : G.threshold ≤ (A ∪ range G.threshold).card :=
      (card_range _).symm.trans_le (card_le_card subset_union_right)
    obtain ⟨I,a,_,k⟩ := exists_subsuperset_card_eq sub (ha.trans G.threshold_bounds.1) hb
    exact ⟨bundle r u.1 I,G.circuit_iff.mpr ⟨u.1,I,k,rfl⟩,
      mem_bundle.mpr ⟨rfl,a (by simp [A])⟩,mem_bundle.mpr ⟨h.symm,a (by simp [A])⟩⟩
  · rintro ⟨_,c,i,j⟩
    exact G.same_row c i j

end Geometry

end Rows

#print axioms Rows.bundle_mono
#print axioms Rows.card_bundle
#print axioms Rows.Geometry.no_partition
#print axioms Rows.Geometry.same_row
#print axioms Rows.Geometry.whole_block
#print axioms Rows.Geometry.circuit_bundle
#print axioms Rows.Geometry.contains_bundle
#print axioms Rows.Geometry.ind_iff
#print axioms Rows.Geometry.circuit_iff
#print axioms Rows.Geometry.threshold_unique
#print axioms Rows.Geometry.common_circuit
