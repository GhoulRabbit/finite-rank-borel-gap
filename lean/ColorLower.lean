import Colors
import SeparatedPairs

/-!
# The lower bound and the precise complexity of the visible structure

One number is written at every point of a block. A transformation of
the colored structure is free to move the points, the blocks and the
rows. The intrinsic row relation and the disjoint numerical pairs recover
the input real at each row.
-/

namespace Rows

open Finset

variable {r : ℕ} {A : Type} {m : ℕ → ℕ}

def paint (r : ℕ) (m : ℕ → ℕ) (s : Input) : Coloring r ℕ :=
  fun u => encode m s u.1 u.2.1

theorem paint_continuous (r : ℕ) (m : ℕ → ℕ) : Continuous (paint r m) := by
  apply continuous_pi
  intro u
  exact (continuous_apply u.2.1).comp ((continuous_apply u.1).comp (encode_continuous m))

def shift (r : ℕ) (p : Equiv.Perm ℕ) : Equiv.Perm (Vertex r) :=
  rearrange p (fun _ => rearrange (Equiv.refl ℕ) (fun _ => Equiv.refl (Fin r)))

theorem shift_apply (p : Equiv.Perm ℕ) (u : Vertex r) :
    shift r p u = (p u.1,u.2) := rfl

theorem paint_match {s t : Input} (h : Jump s t) (r : ℕ) (m : ℕ → ℕ) :
    ∃ p : Equiv.Perm ℕ, ∀ u, paint r m s u = paint r m t (shift r p u) := by
  obtain ⟨p,hp⟩ := code_match h m
  exact ⟨p,fun u => congrFun (hp u.1) u.2.1⟩

namespace Geometry

variable (G : Geometry r)

theorem paint_lower [NeZero r] (hm : Spaced m) :
    Reduces Jump G.Colored (paint r m) := by
  refine ⟨(paint_continuous _ _).measurable,?_⟩
  intro s t
  constructor
  · intro h
    obtain ⟨p,hp⟩ := paint_match h r m
    exact ⟨shift r p,G.preserves_rearrange _ _ _,hp⟩
  · rintro ⟨e,he,c⟩
    obtain ⟨p,q,f,rfl⟩ := he.split
    apply copies_match.mp
    refine ⟨p,?_⟩
    intro j
    funext i
    have hit : bitLabel m (copies s j) i = bitLabel m (copies t (p j)) (q j i) :=
      c (j,i,0)
    obtain ⟨a,b⟩ := hm.decoded hit
    exact b.trans (congrArg (copies t (p j)) a.symm)

theorem recolor_iff {f : ℕ → A} (hf : Function.Injective f) {x y : Coloring r ℕ} :
    G.Colored (f ∘ x) (f ∘ y) ↔ G.Colored x y := by
  constructor
  · rintro ⟨e,h,a⟩
    exact ⟨e,h,fun u => hf (a u)⟩
  · rintro ⟨e,h,a⟩
    exact ⟨e,h,fun u => congrArg f (a u)⟩

theorem infinite_lower [NeZero r] (A : Type) [Infinite A] [MeasurableSpace A] :
    ∃ f : Input → Coloring r A, Reduces Jump G.Colored f := by
  let f := Infinite.natEmbedding A
  let m := evenPairs 0
  refine ⟨fun x => f ∘ paint r m x,?_,?_⟩
  · apply measurable_pi_lambda
    intro u
    exact (measurable_of_countable f).comp
      ((measurable_pi_apply u).comp (paint_continuous r m).measurable)
  · intro s t
    rw [G.recolor_iff f.injective]
    exact (G.paint_lower (even_spaced 0)).2 s t

/-- For a countably infinite set of colors these marked structures
are precisely at the first Friedman–Stanley jump. This theorem concerns
the finite-independence relation on the visible points. -/
theorem countably_infinite_exact [NeZero r] (A : Type) [Countable A] [Infinite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    (∃ f : Coloring r A → Input, Reduces G.Colored Jump f) ∧
    (∃ f : Input → Coloring r A, Reduces Jump G.Colored f) :=
  ⟨G.countable_upper A,G.infinite_lower A⟩

end Geometry

end Rows

#print axioms Rows.paint_continuous
#print axioms Rows.shift_apply
#print axioms Rows.paint_match
#print axioms Rows.Geometry.paint_lower
#print axioms Rows.Geometry.recolor_iff
#print axioms Rows.Geometry.infinite_lower
#print axioms Rows.Geometry.countably_infinite_exact
