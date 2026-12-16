import Trade.Assembling
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Simultaneous positive tests with a shared input. Read only support,
so the number of ways to witness one input never changes its Boolean value. -/
noncomputable section
open scoped Classical
namespace Witness.Face
open Chart

variable {I : Type} [DecidableEq I]

def inputs (I : Type) : Chart (Finset I) where
  Obj _ := Finset I
  res _ x := x
  ident _ := rfl
  comp _ _ _ := rfl

variable {P Q : Chart.{0,0} (Finset I)}
  (f : Hom P (inputs I)) (g : Hom Q (inputs I))

def hit (s x : Finset I) : Prop := ∃ a, f.obj s a = x

omit [DecidableEq I] in
theorem restrict {s t x : Finset I} (le : s ⊆ t) (h : hit f t x) : hit f s x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨P.res le a, f.comm le a⟩

def merge : Hom (join f g) (inputs I) := (joinLeft f g).thenMap f

omit [DecidableEq I] in
theorem hit_merge (s x : Finset I) :
    hit (merge f g) s x ↔ hit f s x ∧ hit g s x := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,eq⟩,rfl⟩
    exact ⟨⟨a,rfl⟩,⟨b,eq.symm⟩⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,eq⟩⟩
    exact ⟨⟨⟨a,b⟩,eq.symm⟩,rfl⟩

abbrev Rule (I : Type) := Finset I → Finset I

def presents (A : Rule I) : Prop := ∀ s x, hit f s x ↔ s ⊆ A x

def active (A : Rule I) : Chart (Finset I) where
  Obj s := {x : Finset I // s ⊆ A x}
  res h x := ⟨x.val, Finset.Subset.trans h x.property⟩
  ident _ := rfl
  comp _ _ _ := rfl

def label (A : Rule I) : Hom (active A) (inputs I) where
  obj _ x := x.val
  comm _ _ := rfl

omit [DecidableEq I] in
theorem label_presents (A : Rule I) : presents (label A) A := by
  intro s x
  constructor
  · rintro ⟨⟨x,h⟩,rfl⟩
    exact h
  · exact fun h => ⟨⟨x,h⟩, rfl⟩

theorem merge_presents {A B : Rule I} (ha : presents f A) (hb : presents g B) :
    presents (merge f g) (fun x => A x ∩ B x) := by
  intro s x
  rw [hit_merge,ha,hb]
  exact ⟨fun h i hi => Finset.mem_inter.mpr ⟨h.1 hi,h.2 hi⟩,
    fun h => ⟨fun _ hi => (Finset.mem_inter.mp (h hi)).1,
      fun _ hi => (Finset.mem_inter.mp (h hi)).2⟩⟩

/-- The visible portion of support consists of pairs of nested faces. -/
def agrees : Prop := ∀ s x : Finset I, x ⊆ s → (hit f s x ↔ hit g s x)

def balance (s : Finset I) : ℤ :=
  ∑ x ∈ s.powerset, if hit f s x then (-1:ℤ) ^ (s.card - x.card) else 0

def score (s : Finset I) : ℤ := ∑ t ∈ s.powerset, balance f t

end Witness.Face

#print axioms Witness.Face.inputs
#print axioms Witness.Face.hit
#print axioms Witness.Face.restrict
#print axioms Witness.Face.merge
#print axioms Witness.Face.hit_merge
#print axioms Witness.Face.presents
#print axioms Witness.Face.active
#print axioms Witness.Face.label
#print axioms Witness.Face.label_presents
#print axioms Witness.Face.merge_presents
#print axioms Witness.Face.agrees
#print axioms Witness.Face.balance
#print axioms Witness.Face.score
