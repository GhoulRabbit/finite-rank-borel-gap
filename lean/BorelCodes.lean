import Multiplicity
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel multiplicities and countable sets

Finite lower bounds on a multiplicity are countable unions of finite
intersections. For a sequence of possibly uncountably many types, list
the type together with each finite multiplicity test which it passes.
This converts the existence of a matching permutation to equality of
countable sets without a Borel choice of a matching.
-/

namespace Rows

abbrev Bits := ℕ → Bool
abbrev Input := ℕ → Bits

def Jump (x y : Input) : Prop := Set.range x = Set.range y

def Reduces {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (R : X → X → Prop) (Q : Y → Y → Prop) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ x y, R x y ↔ Q (f x) (f y)

variable {A B X : Type}

theorem zero_hits (s : ℕ → A) (b : A) : Hits s b 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem hits_measurable [MeasurableSpace X] {s : X → ℕ → A} {b : X → A}
    (h : ∀ i, MeasurableSet {x | s x i = b x}) (n : ℕ) :
    MeasurableSet {x | Hits (s x) (b x) n} := by
  unfold Hits
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro p
  rw [Set.setOf_and, Set.setOf_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => h (p i))

theorem count_measurable [MeasurableSpace X] {s : X → ℕ → A} {b : X → A}
    (h : ∀ i, MeasurableSet {x | s x i = b x}) :
    Measurable (fun x => count (s x) (b x)) := by
  apply measurable_to_countable
  intro y
  change MeasurableSet {x | count (s x) (b x) = count (s y) (b y)}
  simp only [count_eq_hits]
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro n
  by_cases k : Hits (s y) (b y) n
  · simp only [k,iff_true]
    exact hits_measurable h n
  · simp only [k,iff_false]
    exact (hits_measurable h n).compl

theorem measurable_same [MeasurableSpace X] [Countable B] {f g : X → B → ℕ}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  simp only [funext_iff,Set.setOf_forall]
  apply MeasurableSet.iInter
  intro b
  have u : Measurable (fun x => f x b) := (measurable_pi_apply b).comp hf
  have v : Measurable (fun x => g x b) := (measurable_pi_apply b).comp hg
  have key : {x | f x b = g x b} =
      ⋃ n : ℕ, {x | f x b = n} ∩ {x | g x b = n} := by
    ext x
    simp [eq_comm]
  rw [key]
  exact MeasurableSet.iUnion fun n => (u (measurableSet_singleton n)).inter
    (v (measurableSet_singleton n))

open Classical in
noncomputable def tagged (s : ℕ → A) : ℕ → A × ℕ := fun k =>
  let i := (Nat.unpair k).1
  let n := (Nat.unpair k).2
  (s i, if Hits s (s i) (n+1) then n else 0)

theorem tagged_occurs {s : ℕ → A} {a : A} {n : ℕ} :
    (a,n) ∈ Set.range (tagged s) ↔ Hits s a (n+1) := by
  classical
  constructor
  · rintro ⟨k,h⟩
    simp only [tagged,Prod.mk.injEq] at h
    obtain ⟨rfl,b⟩ := h
    split at b
    · rename_i hit
      rwa [b] at hit
    · subst n
      exact ⟨fun _ => (Nat.unpair k).1,fun _ _ _ => Fin.ext (by omega),fun _ => rfl⟩
  · intro h
    obtain ⟨p,_,hp⟩ := id h
    exact ⟨Nat.pair (p 0) n,by simp [tagged,hp,h]⟩

theorem tagged_matches {s t : ℕ → A} :
    Set.range (tagged s) = Set.range (tagged t) ↔ Matches s t := by
  rw [match_iff_count]
  constructor
  · intro h
    funext a
    apply count_eq_hits.mpr
    intro n
    cases n with
    | zero => exact iff_of_true (zero_hits _ _) (zero_hits _ _)
    | succ k => rw [← tagged_occurs,← tagged_occurs,h]
  · intro h
    ext ⟨a,n⟩
    rw [tagged_occurs,tagged_occurs]
    exact count_eq_hits.mp (congrFun h a) (n+1)

theorem tagged_measurable [MeasurableSpace X] [Countable B] {x : X → ℕ → B → ℕ}
    (h : Measurable x) (k : ℕ) :
    Measurable (fun a => tagged (x a) k) := by
  classical
  let i := (Nat.unpair k).1
  let n := (Nat.unpair k).2
  have all (j : ℕ) : Measurable (fun a => x a j) := (measurable_pi_apply j).comp h
  have test : MeasurableSet {a | Hits (x a) (x a i) (n+1)} :=
    hits_measurable (fun j => measurable_same (all j) (all i)) _
  exact (all i).prodMk (Measurable.ite test measurable_const measurable_const)

/-- Code the graph of a countably indexed list of natural numbers by bits. -/
noncomputable def graph [Countable B] (x : B → ℕ) : Bits := by
  letI := Encodable.ofCountable (B × ℕ)
  exact fun k => match Encodable.decode (α:=B × ℕ) k with
    | none => false
    | some (b,n) => decide (x b = n)

theorem graph_injective [Countable B] : Function.Injective (graph (B:=B)) := by
  letI := Encodable.ofCountable (B × ℕ)
  intro s t h
  funext b
  have k := congrFun h (Encodable.encode (b,t b))
  simpa [graph,Encodable.encodek] using k

theorem graph_measurable [Countable B] : Measurable (graph (B:=B)) := by
  letI := Encodable.ofCountable (B × ℕ)
  apply measurable_pi_lambda
  intro k
  unfold graph
  cases Encodable.decode (α:=B × ℕ) k with
  | none => exact measurable_const
  | some pair =>
      exact (measurable_of_countable (fun m : ℕ => decide (m = pair.2))).comp
        (measurable_pi_apply pair.1)

def pack (p : (B → ℕ) × ℕ) : Option B → ℕ
  | none => p.2
  | some b => p.1 b

theorem pack_injective : Function.Injective (pack (B:=B)) := by
  intro p q h
  exact Prod.ext (funext (fun b => congrFun h (some b))) (congrFun h none)

theorem pack_measurable : Measurable (pack (B:=B)) := by
  apply measurable_pi_lambda
  rintro (_|b)
  · exact measurable_snd
  · exact (measurable_pi_apply b).comp measurable_fst

noncomputable def listTypes [Countable B] (s : ℕ → B → ℕ) : Input :=
  fun n => graph (pack (tagged s n))

theorem listTypes_measurable [Countable B] : Measurable (listTypes (B:=B)) := by
  apply measurable_pi_lambda
  intro k
  exact graph_measurable.comp (pack_measurable.comp (tagged_measurable measurable_id k))

theorem listTypes_jump [Countable B] {s t : ℕ → B → ℕ} :
    Jump (listTypes s) (listTypes t) ↔ Matches s t := by
  rw [← tagged_matches]
  have eq (u : ℕ → B → ℕ) :
      Set.range (listTypes u) = (graph ∘ pack) '' (Set.range (tagged u)) := by
    rw [← Set.range_comp]
    rfl
  unfold Jump
  rw [eq,eq]
  exact (Set.image_injective.mpr (graph_injective.comp pack_injective)).eq_iff

end Rows

#print axioms Rows.zero_hits
#print axioms Rows.hits_measurable
#print axioms Rows.count_measurable
#print axioms Rows.measurable_same
#print axioms Rows.tagged_occurs
#print axioms Rows.tagged_matches
#print axioms Rows.tagged_measurable
#print axioms Rows.graph_injective
#print axioms Rows.graph_measurable
#print axioms Rows.pack_injective
#print axioms Rows.pack_measurable
#print axioms Rows.listTypes_measurable
#print axioms Rows.listTypes_jump
