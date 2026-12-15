import BlockSymmetry
import BorelCodes

/-!
# The upper bounds for colored visible structures

The complete invariant of a block is the finite orbit of its tuple of
colors. A row is classified by the multiplicities of these block types.
Classifying the whole structure requires one more layer of multiplicities.
For finite colors there are only countably many row types.
-/

namespace Rows

open Finset

variable {r : ℕ} {A : Type}

abbrev Coloring (r : ℕ) (A : Type) := Vertex r → A
abbrev Kind (r : ℕ) (A : Type) := Finset (Fin r → A)

open Classical in
noncomputable def kind (a : Fin r → A) : Kind r A :=
  univ.image fun p : Equiv.Perm (Fin r) => a ∘ p

theorem kind_iff {a b : Fin r → A} :
    kind a = kind b ↔ ∃ p : Equiv.Perm (Fin r), ∀ t, a t = b (p t) := by
  classical
  constructor
  · intro h
    have i : a ∈ kind a := mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩
    rw [h] at i
    obtain ⟨p,_,e⟩ := mem_image.mp i
    exact ⟨p,fun t => congrFun e.symm t⟩
  · rintro ⟨p,h⟩
    ext t
    constructor
    · intro i
      obtain ⟨q,_,rfl⟩ := mem_image.mp i
      exact mem_image.mpr ⟨q.trans p,mem_univ _,funext (fun j => (h (q j)).symm)⟩
    · intro i
      obtain ⟨q,_,rfl⟩ := mem_image.mp i
      refine mem_image.mpr ⟨q.trans p.symm,mem_univ _,?_⟩
      funext j
      exact (h _).trans (congrArg b (p.apply_symm_apply (q j)))

noncomputable def patterns (x : Coloring r A) (j i : ℕ) : Kind r A :=
  kind (fun t => x (j,i,t))

noncomputable def profiles (x : Coloring r A) (j : ℕ) : Kind r A → ℕ :=
  count (patterns x j)

theorem profiles_measurable [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    Measurable (profiles (r:=r) (A:=A)) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro b
  apply count_measurable
  intro i
  have proj : Measurable (fun x : Coloring r A => fun t => x (j,i,t)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (j,i,t))
  exact proj (Set.Countable.measurableSet (Set.to_countable {a | kind a = b}))

namespace Geometry

variable (G : Geometry r)

/-- Isomorphism of colored finite-independence structures. -/
def Colored (x y : Coloring r A) : Prop :=
  ∃ e : Equiv.Perm (Vertex r), G.Preserves e ∧ ∀ v, x v = y (e v)

theorem colored_iff_profiles [NeZero r] {x y : Coloring r A} :
    G.Colored x y ↔ Matches (profiles x) (profiles y) := by
  constructor
  · rintro ⟨e,h,c⟩
    obtain ⟨p,q,f,rfl⟩ := h.split
    refine ⟨p,?_⟩
    intro j
    apply match_iff_count.mp
    exact ⟨q j,fun i => kind_iff.mpr ⟨f j i,fun t => c (j,i,t)⟩⟩
  · rintro ⟨p,h⟩
    have rows (j) : Matches (patterns x j) (patterns y (p j)) := match_iff_count.mpr (h j)
    choose q k using rows
    choose f s using fun j i => kind_iff.mp (k j i)
    refine ⟨_,G.preserves_rearrange p q f,?_⟩
    rintro ⟨j,i,t⟩
    exact s j i t

/-- A countable alphabet gives an upper bound by equality of countable
sets of reals. -/
theorem countable_upper [NeZero r] (A : Type) [Countable A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    ∃ f : Coloring r A → Input, Reduces G.Colored Jump f := by
  refine ⟨listTypes ∘ profiles,listTypes_measurable.comp profiles_measurable,?_⟩
  intro x y
  rw [G.colored_iff_profiles,Function.comp_apply,Function.comp_apply,listTypes_jump]

/-- With only finitely many colors, row profiles themselves have
countably many possible values. Their multiplicities fit in one real. -/
theorem finite_smooth [NeZero r] (A : Type) [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    ∃ f : Coloring r A → Bits, Reduces G.Colored Eq f := by
  classical
  letI := Fintype.ofFinite A
  have h : Measurable (fun x : Coloring r A => count (profiles x)) := by
    apply measurable_pi_lambda
    intro b
    apply count_measurable
    intro j
    exact measurable_same ((measurable_pi_apply j).comp profiles_measurable) measurable_const
  refine ⟨_,graph_measurable.comp h,?_⟩
  intro x y
  rw [G.colored_iff_profiles,match_iff_count,Function.comp_apply,Function.comp_apply]
  exact graph_injective.eq_iff.symm

end Geometry

end Rows

#print axioms Rows.kind_iff
#print axioms Rows.profiles_measurable
#print axioms Rows.Geometry.colored_iff_profiles
#print axioms Rows.Geometry.countable_upper
#print axioms Rows.Geometry.finite_smooth
