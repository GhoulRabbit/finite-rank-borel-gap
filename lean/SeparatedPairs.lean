import BorelCodes
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-!
# Separated pairs of finite labels

The input is a sequence of binary reals. Each real is repeated infinitely
often before its bits are recorded. An arbitrary lower bound may be imposed
at each column. This allows finite dimensions already present in the
initial model to be retained.
-/

namespace Rows

open Finset

def Spaced (m : ℕ → ℕ) : Prop := ∀ ⦃i j⦄, i < j → m i + 1 < m j

def floorPairs (h : ℕ → ℕ) (i : ℕ) : ℕ := (range (i+1)).sup h + 2*i

theorem above_floor (h : ℕ → ℕ) (i : ℕ) : h i ≤ floorPairs h i := by
  have a : h i ≤ (range (i+1)).sup h := le_sup (f:=h) (mem_range.mpr (Nat.lt_succ_self _))
  exact a.trans (Nat.le_add_right _ _)

theorem floor_spaced (h : ℕ → ℕ) : Spaced (floorPairs h) := by
  intro i j k
  have l : (range (i+1)).sup h ≤ (range (j+1)).sup h :=
    Finset.sup_mono (range_mono (Nat.succ_le_succ k.le))
  unfold floorPairs
  omega

def evenPairs (h : ℕ) (i : ℕ) : ℕ := h + 2*i

theorem even_spaced (h : ℕ) : Spaced (evenPairs h) := by
  intro i j h
  unfold evenPairs
  omega

def bitLabel (m : ℕ → ℕ) (x : Bits) (i : ℕ) : ℕ := m i + (x i).toNat

variable {m : ℕ → ℕ} {x y : Bits} {i j : ℕ}

theorem Spaced.decoded (hm : Spaced m) (k : bitLabel m x i = bitLabel m y j) :
    i = j ∧ x i = y j := by
  unfold bitLabel at k
  have one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have ex := one (x i)
  have ey := one (y j)
  have h : i = j := by
    rcases lt_trichotomy i j with a|a|a
    · have := hm a
      omega
    · exact a
    · have := hm a
      omega
  subst j
  exact ⟨rfl,by cases u : x i <;> cases v : y i <;> simp [u,v] at *⟩

theorem Spaced.range_bits (hm : Spaced m) :
    Set.range (bitLabel m x) = Set.range (bitLabel m y) ↔ x = y := by
  refine ⟨?_,fun h => h ▸ rfl⟩
  intro h
  funext i
  obtain ⟨j,hj⟩ := h ▸ (show bitLabel m x i ∈ Set.range (bitLabel m x) from ⟨i,rfl⟩)
  obtain ⟨rfl,k⟩ := hm.decoded hj.symm
  exact k

abbrev Table := ℕ → ℕ → ℕ

def encode (m : ℕ → ℕ) (x : Input) : Table := fun j => bitLabel m (copies x j)

theorem encode_continuous (m : ℕ → ℕ) : Continuous (encode m) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  have c : Continuous (fun b : Bool => m i + b.toNat) := continuous_of_discreteTopology
  exact c.comp ((continuous_apply i).comp (continuous_apply (Nat.unpair j).1))

theorem code_match {s t : Input} (eq : Jump s t) (m : ℕ → ℕ) :
    ∃ p : Equiv.Perm ℕ, ∀ j, encode m s j = encode m t (p j) := by
  obtain ⟨p,h⟩ := copies_match.mpr eq
  exact ⟨p,fun j => congrArg (bitLabel m) (h j)⟩

/-- Compare the sets of finite dimensions at points, allowing the points
to be reordered. The positions of the labels at a point are forgotten. -/
def PointSame (u v : Table) : Prop :=
  ∃ p : Equiv.Perm ℕ, ∀ j, Set.range (u j) = Set.range (v (p j))

theorem point_lower (hm : Spaced m) : Reduces Jump PointSame (encode m) := by
  refine ⟨(encode_continuous m).measurable,?_⟩
  intro s t
  constructor
  · intro h
    obtain ⟨p,k⟩ := code_match h m
    exact ⟨p,fun j => congrArg Set.range (k j)⟩
  · rintro ⟨p,h⟩
    exact copies_match.mp ⟨p,fun j => hm.range_bits.mp (h j)⟩

open Classical in
noncomputable def pointProfiles (u : Table) : Table :=
  fun j b => if ∃ i, u j i = b then 1 else 0

theorem point_profiles_eq {u v : Table} :
    PointSame u v ↔ Matches (pointProfiles u) (pointProfiles v) := by
  classical
  unfold PointSame Matches
  apply exists_congr
  intro p
  apply forall_congr'
  intro j
  rw [Set.ext_iff,funext_iff]
  apply forall_congr'
  intro b
  change ((∃ i, u j i = b) ↔ (∃ i, v (p j) i = b)) ↔ _
  by_cases a : ∃ i, u j i = b <;> by_cases c : ∃ i, v (p j) i = b <;>
    simp [pointProfiles,a,c]

theorem point_profiles_measurable : Measurable pointProfiles := by
  classical
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro b
  have k : MeasurableSet {u : Table | ∃ i, u j i = b} := by
    rw [Set.setOf_exists]
    refine MeasurableSet.iUnion (fun i => ?_)
    have c : Measurable (fun u : Table => u j i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply j)
    exact c (measurableSet_singleton b)
  exact Measurable.ite k measurable_const measurable_const

theorem point_upper : Reduces PointSame Jump (listTypes ∘ pointProfiles) :=
  ⟨listTypes_measurable.comp point_profiles_measurable,
   fun _ _ => point_profiles_eq.trans listTypes_jump.symm⟩

end Rows

#print axioms Rows.above_floor
#print axioms Rows.floor_spaced
#print axioms Rows.even_spaced
#print axioms Rows.Spaced.decoded
#print axioms Rows.Spaced.range_bits
#print axioms Rows.encode_continuous
#print axioms Rows.code_match
#print axioms Rows.point_lower
#print axioms Rows.point_profiles_eq
#print axioms Rows.point_profiles_measurable
#print axioms Rows.point_upper
