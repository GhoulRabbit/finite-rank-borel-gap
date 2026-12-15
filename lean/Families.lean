import Visible
import BlockPalette

/-!
# Exact complexity on the parameter space of a filling

When all positions of a block receive the same final dimension, an
isomorphism of visible points can be replaced by a permutation of whole
rows and of whole blocks in each row. The filling need only lift these
permutations. It need not lift arbitrary permutations within a block.
The relation below is a pullback along the parametrization. There is no
assumption that its range, or the saturation of its range, is Borel.
-/

namespace Rows

variable {Y A : Type} [MeasurableSpace Y] {R : Y → Y → Prop}
    {r : ℕ} {G : Geometry r} {V : View R}

/-- The order of individual tuple positions in a block is fixed here. -/
def move (r : ℕ) (p : Equiv.Perm ℕ) (q : ℕ → Equiv.Perm ℕ) : Equiv.Perm (Vertex r) :=
  rearrange p (fun j => rearrange (q j) (fun _ => Equiv.refl _))

/-- The input facts used from the dimension calculation and the
extension property. Changes among the classes within a block are
deliberately absent from the lifting hypothesis. -/
structure Filling {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}
    {r : ℕ} (V : View R) (G : Geometry r) where
  h : Fin r → ℕ
  make : Coloring r ℕ → Y
  mark : Marking V make (Vertex r)
  measurable : Measurable make
  labels : ∀ a u, mark.data a u = blockLabels h a u
  points : ∀ a S, mark.ind a S ↔ G.ind S
  lift : ∀ a b (p : Equiv.Perm ℕ) (q : ℕ → Equiv.Perm ℕ),
    (∀ u, a u = b (move r p q u)) → R (make a) (make b)

namespace Filling

variable (L : Filling V G)

def increments (d : A → ℕ) (x : ArrayOf A) : Coloring r ℕ :=
  fun u => largest L.h + d (x u.1 u.2.1) - L.h u.2.2

def family (d : A → ℕ) (x : ArrayOf A) : Y :=
  L.make (L.increments d x)

def relation (d : A → ℕ) (x y : ArrayOf A) : Prop :=
  R (L.family d x) (L.family d y)

theorem family_measurable [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] (d : A → ℕ) : Measurable (L.family d) := by
  apply L.measurable.comp
  apply measurable_pi_lambda
  intro u
  have a := measurable_of_countable (fun v : A => largest L.h + d v - L.h u.2.2)
  exact a.comp ((measurable_pi_apply u.2.1).comp (measurable_pi_apply u.1))

theorem final_value (d : A → ℕ) (x : ArrayOf A) (u : Vertex r) :
    L.mark.data (L.increments d x) u = {largest L.h + d (x u.1 u.2.1)} := by
  have k : L.h u.2.2 ≤ largest L.h := Finset.le_sup (f:=L.h) (Finset.mem_univ _)
  rw [L.labels]
  unfold blockLabels increments
  rw [Nat.add_sub_of_le (k.trans (Nat.le_add_right _ _))]

/-- Exact orbit criterion on arrays of block-constant final dimensions. -/
theorem relation_iff [NeZero r] {d : A → ℕ} (hd : Function.Injective d)
    {x y : ArrayOf A} :
    L.relation d x y ↔ blockMatch x y := by
  constructor
  · intro b
    obtain ⟨e,a,k⟩ := L.mark.reflects (a:=L.increments d x) (b:=L.increments d y) b
    apply G.uniform_iff.mp
    refine ⟨e,fun S => ?_,fun u => ?_⟩
    · simpa only [L.points] using k S
    · have i := a u
      rw [L.final_value,L.final_value] at i
      exact hd (Nat.add_left_cancel (Set.singleton_injective i))
  · rintro ⟨p,h⟩
    choose q a using h
    apply L.lift (L.increments d x) (L.increments d y) p q
    rintro ⟨j,i,t⟩
    change largest L.h + d (x j i) - L.h t = largest L.h + d (y (p j) (q j i)) - L.h t
    rw [a]

theorem relation_eq [NeZero r] {d : A → ℕ} (hd : Function.Injective d) :
    L.relation d = blockMatch := by
  funext x y
  exact propext (L.relation_iff hd)

theorem finite_palette [NeZero r] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] [Nontrivial A] {d : A → ℕ} (hd : Function.Injective d) :
    Measurable (L.family d) ∧
    Bireducible (L.relation d) (Eq (α:=Bits)) := by
  rw [L.relation_eq hd]
  exact ⟨L.family_measurable _,G.uniform_finite A⟩

theorem infinite_palette [NeZero r] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] [Infinite A] {d : A → ℕ} (hd : Function.Injective d) :
    Measurable (L.family d) ∧ Bireducible (L.relation d) Jump := by
  rw [L.relation_eq hd]
  exact ⟨L.family_measurable _,G.uniform_infinite A⟩

theorem one_color [NeZero r] [Subsingleton A] (d : A → ℕ) (x y : ArrayOf A) :
    L.relation d x y := by
  apply (L.relation_iff (d:=d) (fun _ _ _ => Subsingleton.elim _ _)).mpr
  exact ⟨Equiv.refl _,fun _ => ⟨Equiv.refl _,fun _ => Subsingleton.elim _ _⟩⟩

theorem jump_lower [NeZero r] : Reduces Jump R (L.make ∘ blockIncr L.h) :=
  block_reduction G L.h L.make L.mark L.measurable L.labels L.points
    (fun a b p h => L.lift a b p (fun _ => Equiv.refl _) h)

end Filling

end Rows

#print axioms Rows.Filling.family_measurable
#print axioms Rows.Filling.final_value
#print axioms Rows.Filling.relation_iff
#print axioms Rows.Filling.relation_eq
#print axioms Rows.Filling.finite_palette
#print axioms Rows.Filling.infinite_palette
#print axioms Rows.Filling.one_color
#print axioms Rows.Filling.jump_lower
