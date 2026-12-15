import Circuits

/-!
# Recovering individual blocks and all symmetries

Two vertices occupy the same block precisely when every circuit through
the first contains the second. Thus an arbitrary permutation preserving
independence acts by a permutation of rows, a permutation of blocks in
each row and a permutation of the finite positions in each block.
Conversely every such permutation preserves independence.
-/

namespace Rows

open Finset

variable {A B : Type} {r : ℕ}

/-- Permute rows and then permute individual entries in the old row. -/
def rearrange (p : Equiv.Perm A) (q : A → Equiv.Perm B) : Equiv.Perm (A × B) where
  toFun u := (p u.1,q u.1 u.2)
  invFun v := (p.symm v.1,(q (p.symm v.1)).symm v.2)
  left_inv u := by simp
  right_inv v := by simp

theorem rearrange_apply (p : Equiv.Perm A) (q : A → Equiv.Perm B) (u : A × B) :
    rearrange p q u = (p u.1,q u.1 u.2) := rfl

theorem split_permutation [Nonempty B] (e : Equiv.Perm (A × B))
    (h : ∀ u v, (e u).1 = (e v).1 ↔ u.1 = v.1) :
    ∃ p : Equiv.Perm A, ∃ q : A → Equiv.Perm B, e = rearrange p q := by
  obtain ⟨b⟩ := ‹Nonempty B›
  let f : A → A := fun a => (e (a,b)).1
  have hf (a : A) (z : B) : (e (a,z)).1 = f a := (h _ _).mpr rfl
  have inj : Function.Injective f := fun _ _ k => (h _ _).mp k
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨⟨a,z⟩,hy⟩ := e.surjective (x,b)
    exact ⟨a,(hf a z).symm.trans (congrArg Prod.fst hy)⟩
  let g (a : A) (z : B) := (e (a,z)).2
  have hg (a : A) : Function.Bijective (g a) := by
    constructor
    · intro z t hz
      have eq := e.injective (Prod.ext ((hf a z).trans (hf a t).symm) hz)
      exact congrArg Prod.snd eq
    · intro x
      obtain ⟨⟨c,z⟩,hy⟩ := e.surjective (f a,x)
      have aux := congrArg Prod.fst hy
      have k : c = a := inj ((hf c z).symm.trans aux)
      subst c
      exact ⟨z,congrArg Prod.snd hy⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun a => Equiv.ofBijective _ (hg a),?_⟩
  exact Equiv.ext (fun u => Prod.ext (hf u.1 u.2) rfl)

theorem avoid_one {i k n : ℕ} (ne : i ≠ k) (pos : 1 ≤ n) :
    ∃ I : Finset ℕ, I.card = n ∧ i ∈ I ∧ k ∉ I := by
  let f (l : ℕ) := k+1+l
  let A := (range n).image f
  have h : A.card = n := by
    have inj : Function.Injective f := fun _ _ a => Nat.add_left_cancel a
    rw [card_image_of_injective _ inj,card_range]
  have t : ({i} : Finset ℕ) ⊆ insert i A := singleton_subset_iff.mpr (mem_insert_self _ _)
  have z : n ≤ (insert i A).card := h.symm.trans_le (card_le_card (subset_insert _ _))
  obtain ⟨I,a,b,c⟩ := exists_subsuperset_card_eq t ((card_singleton _).trans_le pos) z
  refine ⟨I,c,singleton_subset_iff.mp a,?_⟩
  intro y
  rcases mem_insert.mp (b y) with rfl | j
  · exact ne rfl
  · obtain ⟨m,_,hm⟩ := mem_image.mp j
    unfold f at hm
    omega

@[simp]
theorem unmap (e : Equiv.Perm A) (S : Finset A) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
  ext t
  simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]

namespace Geometry

variable (G : Geometry r) {S : Finset (Vertex r)} {u v : Vertex r}

theorem same_block :
    (u.1 = v.1 ∧ u.2.1 = v.2.1) ↔
    ∀ S, G.Circuit S → u ∈ S → v ∈ S := by
  constructor
  · rintro ⟨a,b⟩ S h hu
    exact G.whole_block h hu (mem_block.mpr ⟨a.symm,b.symm⟩)
  · intro h
    obtain ⟨T,t,z,_⟩ := G.common_circuit (u:=u) (v:=u) |>.mp rfl
    refine ⟨G.same_row t z (h T t z),?_⟩
    by_contra n
    obtain ⟨I,a,b,c⟩ := avoid_one n ((show 1 ≤ 2 by decide).trans G.threshold_bounds.1)
    have d := G.circuit_iff.mpr ⟨u.1,I,a,rfl⟩
    exact c (mem_bundle.mp (h _ d (mem_bundle.mpr ⟨rfl,b⟩))).2

/-- A permutation of the marked points preserving independence in both
directions. No row, column or position information is supplied. -/
def Preserves (e : Equiv.Perm (Vertex r)) : Prop :=
  ∀ S, G.ind S ↔ G.ind (S.map e.toEmbedding)

variable {G} {e : Equiv.Perm (Vertex r)}

theorem Preserves.inverse (h : G.Preserves e) : G.Preserves e.symm := by
  intro T
  have k := unmap e.symm T
  simp only [Equiv.symm_symm] at k
  simpa only [k] using (h (T.map e.symm.toEmbedding)).symm

theorem Preserves.circuit (h : G.Preserves e) (c : G.Circuit S) :
    G.Circuit (S.map e.toEmbedding) := by
  refine ⟨fun k => c.1 ((h _).mpr k),?_⟩
  intro T t
  apply (h.inverse _).mpr
  apply c.2
  have z := map_ssubset_map (f:=e.symm.toEmbedding) |>.mpr t
  rwa [unmap] at z

theorem Preserves.row (h : G.Preserves e) (a : u.1 = v.1) :
    (e u).1 = (e v).1 := by
  obtain ⟨T,c,i,j⟩ := G.common_circuit.mp a
  exact G.same_row (h.circuit c) (mem_map.mpr ⟨u,i,rfl⟩) (mem_map.mpr ⟨v,j,rfl⟩)

theorem Preserves.block (h : G.Preserves e) (a : u.1 = v.1 ∧ u.2.1 = v.2.1) :
    (e u).1 = (e v).1 ∧ (e u).2.1 = (e v).2.1 := by
  apply G.same_block.mpr
  intro T c i
  have j := h.inverse.circuit c
  have k : u ∈ T.map e.symm.toEmbedding := mem_map.mpr ⟨e u,i,e.symm_apply_apply _⟩
  have z := G.same_block.mp a _ j k
  simpa only [mem_map_equiv,Equiv.symm_symm] using z

theorem Preserves.split [NeZero r] (h : G.Preserves e) :
    ∃ p : Equiv.Perm ℕ, ∃ q : ℕ → Equiv.Perm ℕ,
    ∃ f : ℕ → ℕ → Equiv.Perm (Fin r),
    e = rearrange p (fun j => rearrange (q j) (f j)) := by
  obtain ⟨p,a,rfl⟩ := split_permutation e (by
    intro u v
    exact ⟨fun k => by simpa using h.inverse.row k,h.row⟩)
  have shift (j : ℕ) (u v : ℕ × Fin r) :
      (a j u).1 = (a j v).1 ↔ u.1 = v.1 := by
    constructor
    · intro z
      let l := rearrange p a
      have m : (l (j,u)).1 = (l (j,v)).1 ∧ (l (j,u)).2.1 = (l (j,v)).2.1 := ⟨rfl,z⟩
      simpa [l] using (h.inverse.block m).2
    · intro z
      exact (h.block (u:=(j,u)) (v:=(j,v)) ⟨rfl,z⟩).2
  choose q f d using fun j => split_permutation (a j) (shift j)
  exact ⟨p,q,f,congrArg (rearrange p) (funext d)⟩

variable (G)

theorem moved_bundle (p : Equiv.Perm ℕ) (q : ℕ → Equiv.Perm ℕ)
    (f : ℕ → ℕ → Equiv.Perm (Fin r)) (j : ℕ) (I : Finset ℕ) :
    (bundle r j I).map (rearrange p (fun z => rearrange (q z) (f z))).toEmbedding =
      bundle r (p j) (I.map (q j).toEmbedding) := by
  ext u
  rw [mem_map_equiv,mem_bundle,mem_bundle,mem_map_equiv]
  change (p.symm u.1 = j ∧ (q (p.symm u.1)).symm u.2.1 ∈ I) ↔ _
  rw [Equiv.symm_apply_eq]
  constructor
  · rintro ⟨a,b⟩
    rw [a,Equiv.symm_apply_apply] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨a,by rwa [a,Equiv.symm_apply_apply]⟩

theorem moved_dep (p : Equiv.Perm ℕ) (q : ℕ → Equiv.Perm ℕ)
    (f : ℕ → ℕ → Equiv.Perm (Fin r)) (h : ¬G.ind S) :
    ¬G.ind (S.map (rearrange p (fun j => rearrange (q j) (f j))).toEmbedding) := by
  obtain ⟨j,I,i,k⟩ := G.contains_bundle h
  intro a
  have b := G.hereditary (map_subset_map.mpr k) a
  rw [moved_bundle] at b
  exact G.bad_at ((card_map _).trans i) b

theorem preserves_rearrange (p : Equiv.Perm ℕ) (q : ℕ → Equiv.Perm ℕ)
    (f : ℕ → ℕ → Equiv.Perm (Fin r)) :
    G.Preserves (rearrange p (fun j => rearrange (q j) (f j))) := by
  let t := rearrange p (fun j => rearrange (q j) (f j))
  intro X
  constructor
  · intro a
    by_contra n
    have z : ¬G.ind ((X.map t.toEmbedding).map t.symm.toEmbedding) :=
      G.moved_dep p.symm (fun j => (q (p.symm j)).symm)
        (fun j i => (f (p.symm j) ((q (p.symm j)).symm i)).symm) n
    rw [unmap] at z
    exact z a
  · exact fun b => Classical.byContradiction (fun a => G.moved_dep p q f a b)

theorem symmetries [NeZero r] :
    G.Preserves e ↔ ∃ p : Equiv.Perm ℕ, ∃ q : ℕ → Equiv.Perm ℕ,
      ∃ f : ℕ → ℕ → Equiv.Perm (Fin r),
      e = rearrange p (fun j => rearrange (q j) (f j)) := by
  refine ⟨Preserves.split,?_⟩
  rintro ⟨p,q,f,rfl⟩
  exact G.preserves_rearrange p q f

end Geometry

end Rows

#print axioms Rows.rearrange_apply
#print axioms Rows.split_permutation
#print axioms Rows.avoid_one
#print axioms Rows.unmap
#print axioms Rows.Geometry.same_block
#print axioms Rows.Geometry.Preserves.inverse
#print axioms Rows.Geometry.Preserves.circuit
#print axioms Rows.Geometry.Preserves.row
#print axioms Rows.Geometry.Preserves.block
#print axioms Rows.Geometry.Preserves.split
#print axioms Rows.Geometry.moved_bundle
#print axioms Rows.Geometry.moved_dep
#print axioms Rows.Geometry.preserves_rearrange
#print axioms Rows.Geometry.symmetries
