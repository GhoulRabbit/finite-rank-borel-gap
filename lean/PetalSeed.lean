import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Obtaining one block

The points here are algebraic closures of finite generators. The only
rank facts used are a nonalgebraic forking extension at rank above one
and nonalgebraicity of one rank-one point over another distinct point.
No independence exchange law for the full family is assumed.
-/

namespace Rows

open Finset

structure Supports (P F : Type) [DecidableEq P] where
  ind : Finset P → Prop
  rankOne : P → Prop
  root : P → F
  algebraic : F → P → Prop
  free : F → Finset P → Prop
  empty : ind ∅
  one : ∀ p, ind {p}
  none : ∀ f, free f ∅
  extend : ∀ x X, x ∉ X → ind X → (free (root x) X ↔ ind (insert x X))
  distinct : ∀ x y, rankOne x → rankOne y → x ≠ y → ¬algebraic (root x) y
  higher : ∀ x, ¬rankOne x → ∃ f, ¬algebraic f x ∧ ¬free f {x}

namespace Supports

variable {P F : Type} [DecidableEq P] (S : Supports P F)

/-- Conditions on a finite block and a root in Section 4.2. -/
def Seed (f : F) (X : Finset P) : Prop :=
  X.Nonempty ∧ S.ind X ∧ (∀ x ∈ X, ¬S.algebraic f x) ∧ ¬S.free f X ∧
    ∀ Y, Y ⊂ X → S.free f Y

theorem high_seed {x : P} (a : ¬S.rankOne x) : ∃ f X, S.Seed f X := by
  obtain ⟨f,h,k⟩ := S.higher x a
  refine ⟨f,{x},singleton_nonempty _,S.one x,?_,k,?_⟩
  · intro y hy
    exact mem_singleton.mp hy ▸ h
  · intro Y t
    have l := card_lt_card t
    rw [card_singleton] at l
    have e : Y = ∅ := card_eq_zero.mp (by omega)
    exact e.symm ▸ S.none f

theorem dependent_seed (one : ∀ x, S.rankOne x)
    {Z : Finset P} (d : ¬S.ind Z) : ∃ f X, S.Seed f X := by
  classical
  let B := Z.powerset.filter (fun T => ¬S.ind T)
  have hz : Z ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,d⟩
  obtain ⟨T,hT,m⟩ := exists_min_image B Finset.card ⟨Z,hz⟩
  obtain ⟨a,b⟩ := mem_filter.mp hT
  have ok (A : Finset P) (t : A ⊂ T) : S.ind A := by
    by_contra e
    have i : A ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (t.1.trans (mem_powerset.mp a)),e⟩
    exact Nat.not_le.mpr (card_lt_card t) (m _ i)
  have nonempty : T.Nonempty := by
    by_contra h
    exact b ((not_nonempty_iff_eq_empty.mp h).symm ▸ S.empty)
  obtain ⟨x,hx⟩ := nonempty
  let X := T.erase x
  have xx : x ∉ X := not_mem_erase _ _
  have ins : insert x X = T := insert_erase hx
  have sub : X ⊂ T := erase_ssubset hx
  have i := ok X sub
  refine ⟨S.root x,X,?_,i,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro e
    rw [not_nonempty_iff_eq_empty.mp e,insert_empty_eq] at ins
    exact b (ins ▸ S.one x)
  · intro y hy
    exact S.distinct x y (one _) (one _) (fun h => xx (h.symm ▸ hy))
  · intro k
    exact b (ins ▸ (S.extend x X xx i).mp k)
  · intro Y y
    have u : x ∉ Y := fun o => xx (y.1 o)
    have yT : Y ⊂ T := ⟨y.1.trans sub.1,fun l => u (l hx)⟩
    apply (S.extend x Y u (ok _ yT)).mpr
    apply ok
    refine ⟨insert_subset hx yT.1,?_⟩
    intro k
    apply y.2
    intro z w
    exact (mem_insert.mp (k (sub.1 w))).resolve_left (fun h => xx (h ▸ w))

theorem seed_of_failure (h : ¬((∀ x, S.rankOne x) ∧ ∀ X, S.ind X)) :
    ∃ f X, S.Seed f X := by
  by_cases i : ∀ x, S.rankOne x
  · obtain ⟨Z,t⟩ := not_forall.mp (fun a => h ⟨i,a⟩)
    exact S.dependent_seed i t
  · obtain ⟨x,k⟩ := not_forall.mp i
    exact S.high_seed k

end Supports

end Rows

#print axioms Rows.Supports.high_seed
#print axioms Rows.Supports.dependent_seed
#print axioms Rows.Supports.seed_of_failure
