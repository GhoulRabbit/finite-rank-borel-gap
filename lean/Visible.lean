import ColorLower

/-!
# The model-theoretic interface

The points are the distinct supports bearing at least one finite label.
The hypothesis on an isomorphism uses only its action on these points,
finite independence and the sets of dimensions. No row index or marked
class has to be preserved. The filling operation supplies an indexing
of the marked supports. No unmarked support carries a finite label.
-/

namespace Rows

open Finset

variable {Y D I : Type} {R : Y → Y → Prop}

/-- Data visible in an output without names for the distinguished
parameters. A point may carry several finite dimensions. -/
structure View {Y : Type} (R : Y → Y → Prop) where
  Point : Y → Type
  labels : ∀ y, Point y → Set ℕ
  present : ∀ y u, (labels y u).Nonempty
  independent : ∀ y, Finset (Point y) → Prop
  transport : ∀ y z, R y z → ∃ e : Point y ≃ Point z,
    (∀ u, labels y u = labels z (e u)) ∧
    ∀ S, independent y S ↔ independent z (S.map e.toEmbedding)

variable {V : View R} {F : D → Y}

/-- The index is chosen with the construction and is forgotten in the
output. Every visible label occurs on an indexed point. -/
structure Marking (V : View R) (F : D → Y) (I : Type) where
  index : ∀ d, I ↪ V.Point (F d)
  covers : ∀ d u, ∀ n ∈ V.labels (F d) u, ∃ i, index d i = u

namespace Marking

variable (M : Marking V F I)

def data (d : D) (i : I) := V.labels (F d) (M.index d i)

def ind (d : D) (S : Finset I) := V.independent (F d) (S.map (M.index d))

theorem index_onto (d : D) : Function.Surjective (M.index d) := by
  intro u
  obtain ⟨n,h⟩ := V.present (F d) u
  exact M.covers d u n h

noncomputable def listing (d : D) : I ≃ V.Point (F d) :=
  Equiv.ofBijective (M.index d) ⟨(M.index d).injective,M.index_onto d⟩

theorem reflects {a b : D} (h : R (F a) (F b)) :
    ∃ p : Equiv.Perm I, (∀ i, M.data a i = M.data b (p i)) ∧
      ∀ S, M.ind a S ↔ M.ind b (S.map p.toEmbedding) := by
  obtain ⟨e,k,l⟩ := V.transport _ _ h
  let p := ((M.listing a).trans e).trans (M.listing b).symm
  have c (i : I) : M.index b (p i) = e (M.index a i) :=
    (M.listing b).apply_symm_apply _
  refine ⟨p,?_,?_⟩
  · intro i
    unfold data
    rw [c,k]
  · intro S
    have t : p.toEmbedding.trans (M.index b) = (M.index a).trans e.toEmbedding :=
      Function.Embedding.ext c
    unfold ind
    rw [l,map_map,map_map,t]

end Marking

/-- Final dimensions at a support with countably many marked classes. -/
def pointLabels (h : ℕ → ℕ) (a : Table) (j : ℕ) : Set ℕ :=
  Set.range (fun i => h i + a j i)

/-- Each increment is nonnegative and computed from just one bit. -/
def pointIncr (h : ℕ → ℕ) (s : Input) : Table :=
  fun j i => encode (floorPairs h) s j i - h i

theorem point_restore (h : ℕ → ℕ) (s : Input) (j : ℕ) :
    pointLabels h (pointIncr h s) j = Set.range (encode (floorPairs h) s j) := by
  unfold pointLabels
  apply congrArg Set.range
  funext i
  exact Nat.add_sub_of_le ((above_floor h i).trans (Nat.le_add_right _ _))

theorem point_continuous (h : ℕ → ℕ) : Continuous (pointIncr h) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  have k : Continuous (fun n : ℕ => n - h i) := continuous_of_discreteTopology
  exact k.comp ((continuous_apply i).comp ((continuous_apply j).comp (encode_continuous _)))

/-- The one-point construction of Section 4.1. Only literal permutations
of the prescribed rows need to lift to isomorphisms. -/
theorem point_reduction [MeasurableSpace Y] (h : ℕ → ℕ)
    (F : Table → Y) (M : Marking V F ℕ)
    (hf : Measurable F)
    (labels : ∀ a j, M.data a j = pointLabels h a j)
    (lift : ∀ a b (p : Equiv.Perm ℕ), (∀ j, a j = b (p j)) → R (F a) (F b)) :
    Reduces Jump R (F ∘ pointIncr h) := by
  refine ⟨hf.comp (point_continuous h).measurable,?_⟩
  intro s t
  constructor
  · intro k
    obtain ⟨p,a⟩ := code_match k (floorPairs h)
    refine lift _ _ p (fun j => ?_)
    funext i
    unfold pointIncr
    rw [a]
  · intro k
    obtain ⟨p,a,_⟩ := M.reflects k
    apply (point_lower (floor_spaced h)).2 s t |>.mpr
    refine ⟨p,fun j => ?_⟩
    simpa only [labels,point_restore] using a j

variable {r : ℕ}

def largest (h : Fin r → ℕ) : ℕ := univ.sup h

def blockLabels (h : Fin r → ℕ) (a : Coloring r ℕ) (u : Vertex r) : Set ℕ :=
  {h u.2.2 + a u}

def blockIncr (h : Fin r → ℕ) (s : Input) : Coloring r ℕ :=
  fun u => paint r (evenPairs (largest h)) s u - h u.2.2

theorem block_restore (h : Fin r → ℕ) (s : Input) (u : Vertex r) :
    blockLabels h (blockIncr h s) u = {paint r (evenPairs (largest h)) s u} := by
  have k : h u.2.2 ≤ largest h := le_sup (f:=h) (mem_univ _)
  unfold blockLabels blockIncr paint encode bitLabel evenPairs
  rw [Nat.add_sub_of_le ((k.trans (Nat.le_add_right _ (2*u.2.1))).trans
    (Nat.le_add_right _ ((copies s u.1) u.2.1).toNat))]

theorem block_continuous (h : Fin r → ℕ) : Continuous (blockIncr h) := by
  apply continuous_pi
  intro u
  have k : Continuous (fun n : ℕ => n - h u.2.2) := continuous_of_discreteTopology
  exact k.comp ((continuous_apply u).comp (paint_continuous _ _))

/-- The block construction of Section 4.2. The output isomorphism in
the reverse implication can move supports arbitrarily subject to the
intrinsic data in View. -/
theorem block_reduction [NeZero r] [MeasurableSpace Y] (G : Geometry r)
    (h : Fin r → ℕ) (F : Coloring r ℕ → Y) (M : Marking V F (Vertex r))
    (hf : Measurable F)
    (labels : ∀ a u, M.data a u = blockLabels h a u)
    (points : ∀ a S, M.ind a S ↔ G.ind S)
    (lift : ∀ a b (p : Equiv.Perm ℕ),
      (∀ u, a u = b (shift r p u)) → R (F a) (F b)) :
    Reduces Jump R (F ∘ blockIncr h) := by
  refine ⟨hf.comp (block_continuous h).measurable,?_⟩
  intro s t
  constructor
  · intro k
    obtain ⟨p,a⟩ := paint_match k r (evenPairs (largest h))
    refine lift _ _ p (fun u => ?_)
    unfold blockIncr
    rw [a]
    rfl
  · intro k
    obtain ⟨p,a,b⟩ := M.reflects k
    apply (G.paint_lower (even_spaced (largest h))).2 s t |>.mpr
    refine ⟨p,fun S => ?_,fun u => ?_⟩
    · simpa only [points] using b S
    · have i := a u
      rw [labels,labels,block_restore,block_restore] at i
      exact Set.singleton_injective i

end Rows

#print axioms Rows.Marking.index_onto
#print axioms Rows.Marking.reflects
#print axioms Rows.point_restore
#print axioms Rows.point_continuous
#print axioms Rows.point_reduction
#print axioms Rows.block_restore
#print axioms Rows.block_continuous
#print axioms Rows.block_reduction
