import ColorLower

/-!
# Constant color on each block

The orbit relation on arrays forgets the order of the rows and the
order of the blocks in each row. It occurs already among colorings
constant on every block. Two colors suffice for a copy of equality on
binary reals. Countably many colors allow the whole first jump.
-/

namespace Rows

variable {r : ℕ} {A : Type}

abbrev ArrayOf (A : Type) := ℕ → ℕ → A

def blockMatch (x y : ArrayOf A) : Prop :=
  ∃ p : Equiv.Perm ℕ, ∀ j, Matches (x j) (y (p j))

def uniform (r : ℕ) (x : ArrayOf A) : Coloring r A := fun u => x u.1 u.2.1

theorem uniform_measurable (r : ℕ) [MeasurableSpace A] :
    Measurable (uniform (A:=A) r) := by
  apply measurable_pi_lambda
  intro u
  exact (measurable_pi_apply u.2.1).comp (measurable_pi_apply u.1)

theorem Geometry.uniform_iff [NeZero r] (G : Geometry r) {x y : ArrayOf A} :
    G.Colored (uniform r x) (uniform r y) ↔ blockMatch x y := by
  constructor
  · rintro ⟨e,h,c⟩
    obtain ⟨p,q,f,rfl⟩ := h.split
    exact ⟨p,fun j => ⟨q j,fun i => c (j,i,0)⟩⟩
  · rintro ⟨p,h⟩
    choose q k using h
    exact ⟨_,G.preserves_rearrange p q (fun _ _ => Equiv.refl _),
      fun u => k u.1 u.2.1⟩

/-- A row with exactly n occurrences of a and all remaining entries b. -/
def band (a b : A) (n i : ℕ) := if i < n then a else b

theorem band_le {a b : A} (ne : a ≠ b) {n m : ℕ}
    (p : Equiv.Perm ℕ) (h : ∀ i, band a b n i = band a b m (p i)) : n ≤ m := by
  have lt (i : Fin n) : p i.val < m := by
    by_contra k
    have z := h i.val
    simp [band,i.isLt,k,ne] at z
  let e : Fin n → Fin m := fun i => ⟨p i.val,lt i⟩
  have f : Function.Injective e :=
    fun _ _ z => Fin.ext (p.injective (congrArg Fin.val z))
  simpa using Fintype.card_le_of_injective e f

theorem band_unique {a b : A} (ne : a ≠ b) {n m : ℕ}
    (h : Matches (band a b n) (band a b m)) : n = m := by
  obtain ⟨p,i⟩ := h
  refine le_antisymm (band_le ne p i) (band_le ne p.symm ?_)
  intro k
  rw [i,Equiv.apply_symm_apply]

def stripe (a b : A) (x : Bits) : ArrayOf A :=
  fun j => band a b (bitLabel (evenPairs 0) x j)

theorem stripe_continuous [TopologicalSpace A] (a b : A) : Continuous (stripe a b) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  let f : Bool → A := fun z => band a b (evenPairs 0 j + z.toNat) i
  exact (continuous_of_discreteTopology (f:=f)).comp (continuous_apply j)

theorem stripe_measurable [MeasurableSpace A] (a b : A) : Measurable (stripe a b) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro i
  let f : Bool → A := fun z => band a b (evenPairs 0 j + z.toNat) i
  exact (measurable_of_countable f).comp (measurable_pi_apply j)

theorem stripe_lower [MeasurableSpace A] {a b : A} (h : a ≠ b) :
    Reduces Eq blockMatch (stripe a b) := by
  refine ⟨stripe_measurable a b,?_⟩
  intro s t
  constructor
  · rintro rfl
    exact ⟨Equiv.refl _,fun _ => ⟨Equiv.refl _,fun _ => rfl⟩⟩
  · rintro ⟨p,k⟩
    funext j
    have v : bitLabel (evenPairs 0) s j = bitLabel (evenPairs 0) t (p j) :=
      band_unique h (k j)
    obtain ⟨l,z⟩ := (even_spaced 0).decoded v
    exact z.trans (congrArg t l.symm)

theorem blockMatch_lower (A : Type) [MeasurableSpace A] [Infinite A] :
    ∃ f : Input → ArrayOf A, Reduces Jump blockMatch f := by
  let e := Infinite.natEmbedding A
  let f : Input → ArrayOf A := fun x j i => e (encode (evenPairs 0) x j i)
  refine ⟨f,?_,?_⟩
  · apply measurable_pi_lambda
    intro j
    apply measurable_pi_lambda
    intro i
    exact (measurable_of_countable e).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
        (encode_continuous _).measurable))
  · intro s t
    constructor
    · intro h
      obtain ⟨p,hp⟩ := code_match h (evenPairs 0)
      exact ⟨p,fun j => ⟨Equiv.refl _,fun i => congrArg e (congrFun (hp j) i)⟩⟩
    · rintro ⟨p,hp⟩
      apply ((point_lower (even_spaced 0)).2 s t).mpr
      refine ⟨p,?_⟩
      intro j
      obtain ⟨q,k⟩ := hp j
      exact Matches.range ⟨q,fun i => e.injective (k i)⟩

def Bireducible {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (R : X → X → Prop) (Q : Y → Y → Prop) : Prop :=
  (∃ f : X → Y, Reduces R Q f) ∧ (∃ g : Y → X, Reduces Q R g)

theorem Reduces.trans {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {R : X → X → Prop} {Q : Y → Y → Prop} {S : Z → Z → Prop}
    {f : X → Y} {g : Y → Z} (a : Reduces R Q f) (b : Reduces Q S g) :
    Reduces R S (g ∘ f) :=
  ⟨b.1.comp a.1,fun x y => (a.2 x y).trans (b.2 _ _)⟩

namespace Geometry

variable [NeZero r] (G : Geometry r)

omit [NeZero r] in
theorem one_color [Subsingleton A] (x y : Coloring r A) : G.Colored x y :=
  ⟨_,G.preserves_rearrange (Equiv.refl _) (fun _ => Equiv.refl _) (fun _ _ => Equiv.refl _),
    fun _ => Subsingleton.elim _ _⟩

theorem uniform_one [Subsingleton A] (x y : ArrayOf A) : blockMatch x y :=
  ⟨Equiv.refl _,fun _ => ⟨Equiv.refl _,fun _ => Subsingleton.elim _ _⟩⟩

theorem uniform_reduction (A : Type) [MeasurableSpace A] :
    Reduces blockMatch G.Colored (uniform (A:=A) r) :=
  ⟨uniform_measurable _,fun _ _ => G.uniform_iff.symm⟩

theorem finite_exact (A : Type) [Nontrivial A] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    Bireducible (G.Colored (A:=A)) (Eq (α:=Bits)) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne A
  exact ⟨G.finite_smooth A,⟨_,(stripe_lower h).trans (G.uniform_reduction _)⟩⟩

include G

theorem uniform_finite (A : Type) [Nontrivial A] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    Bireducible (blockMatch (A:=A)) (Eq (α:=Bits)) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne A
  obtain ⟨_,c⟩ := G.finite_smooth A
  exact ⟨⟨_,(G.uniform_reduction _).trans c⟩,⟨_,stripe_lower h⟩⟩

theorem uniform_infinite (A : Type) [Countable A] [Infinite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    Bireducible (blockMatch (A:=A)) Jump := by
  obtain ⟨_,c⟩ := G.countable_upper A
  exact ⟨⟨_,(G.uniform_reduction _).trans c⟩,blockMatch_lower A⟩

end Geometry

end Rows

#print axioms Rows.uniform_measurable
#print axioms Rows.Geometry.uniform_iff
#print axioms Rows.band_le
#print axioms Rows.band_unique
#print axioms Rows.stripe_continuous
#print axioms Rows.stripe_measurable
#print axioms Rows.stripe_lower
#print axioms Rows.blockMatch_lower
#print axioms Rows.Reduces.trans
#print axioms Rows.Geometry.one_color
#print axioms Rows.Geometry.uniform_one
#print axioms Rows.Geometry.uniform_reduction
#print axioms Rows.Geometry.finite_exact
#print axioms Rows.Geometry.uniform_finite
#print axioms Rows.Geometry.uniform_infinite
