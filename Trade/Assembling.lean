import Trade.Witness
import Mathlib.Data.Set.Basic

namespace Witness.Chart

universe u v w z x

variable {B : Type u} [Preorder B]
variable {P : Chart.{u,v} B} {Q : Chart.{u,w} B} {T : Chart.{u,z} B}

/-- A pair of witnesses with exactly the same image in the common chart. -/
def JoinObj (f : Hom P T) (g : Hom Q T) (s : B) :=
  {a : P.Obj s × Q.Obj s // f.obj s a.1 = g.obj s a.2}

def join (f : Hom P T) (g : Hom Q T) : Chart.{u,max v w} B where
  Obj := JoinObj f g
  res h a := ⟨(P.res h a.val.1, Q.res h a.val.2), by
    rw [f.comm, g.comm, a.property]⟩
  ident a := Subtype.ext (Prod.ext (P.ident a.val.1) (Q.ident a.val.2))
  comp h k a := Subtype.ext
    (Prod.ext (P.comp h k a.val.1) (Q.comp h k a.val.2))

def joinLeft (f : Hom P T) (g : Hom Q T) : Hom (join f g) P where
  obj _ a := a.val.1
  comm _ _ := rfl

def joinRight (f : Hom P T) (g : Hom Q T) : Hom (join f g) Q where
  obj _ a := a.val.2
  comm _ _ := rfl

theorem join_square (f : Hom P T) (g : Hom Q T) :
    (joinLeft f g).thenMap f = (joinRight f g).thenMap g := by
  apply Hom.ext
  intro s a
  exact a.property

variable {R : Chart.{u,x} B} {f : Hom P T} {g : Hom Q T}

def joinLift (p : Hom R P) (q : Hom R Q) (agree : p.thenMap f = q.thenMap g) :
    Hom R (join f g) where
  obj s a := ⟨(p.obj s a, q.obj s a), congrArg (fun m : Hom R T => m.obj s a) agree⟩
  comm h a := Subtype.ext (Prod.ext (p.comm h a) (q.comm h a))

theorem join_lift_left (p : Hom R P) (q : Hom R Q) (agree : p.thenMap f = q.thenMap g) :
    (joinLift p q agree).thenMap (joinLeft f g) = p := by
  apply Hom.ext
  intro s a
  rfl

theorem join_lift_right (p : Hom R P) (q : Hom R Q) (agree : p.thenMap f = q.thenMap g) :
    (joinLift p q agree).thenMap (joinRight f g) = q := by
  apply Hom.ext
  intro s a
  rfl

theorem join_hom_ext {m n : Hom R (join f g)}
    (left : m.thenMap (joinLeft f g) = n.thenMap (joinLeft f g))
    (right : m.thenMap (joinRight f g) = n.thenMap (joinRight f g)) : m = n := by
  apply Hom.ext
  intro s a
  exact Subtype.ext (Prod.ext (congrArg (fun p : Hom R P => p.obj s a) left)
    (congrArg (fun q : Hom R Q => q.obj s a) right))

theorem join_universal (p : Hom R P) (q : Hom R Q) (agree : p.thenMap f = q.thenMap g) :
    ∃! m : Hom R (join f g),
      m.thenMap (joinLeft f g) = p ∧ m.thenMap (joinRight f g) = q := by
  refine ⟨joinLift p q agree, ⟨join_lift_left p q agree, join_lift_right p q agree⟩, ?_⟩
  intro m h
  exact join_hom_ext (h.1.trans (join_lift_left p q agree).symm)
    (h.2.trans (join_lift_right p q agree).symm)

theorem join_separated (visible : B → Prop) (hp : P.Separated visible)
    (hq : Q.Separated visible) : (join f g).Separated visible := by
  intro s a b read
  apply Subtype.ext
  apply Prod.ext
  · apply hp s a.val.1 b.val.1
    intro t h ht
    exact congrArg (fun c : JoinObj f g t => c.val.1) (read t h ht)
  · apply hq s a.val.2 b.val.2
    intro t h ht
    exact congrArg (fun c : JoinObj f g t => c.val.2) (read t h ht)

theorem join_feasible_iff (s : B) : (join f g).Feasible s ↔
    (Set.range (f.obj s) ∩ Set.range (g.obj s)).Nonempty := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, agree⟩⟩
    exact ⟨f.obj s a, ⟨a, rfl⟩, ⟨b, agree.symm⟩⟩
  · rintro ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨(a, b), ha.trans hb.symm⟩⟩

theorem join_feasible_projections {s : B} (h : (join f g).Feasible s) :
    P.Feasible s ∧ Q.Feasible s :=
  ⟨h.map ((joinLeft f g).obj s), h.map ((joinRight f g).obj s)⟩

private def constant (X : Type) : Chart ℕ where
  Obj _ := X
  res _ := id
  ident _ := rfl
  comp _ _ _ := rfl

private def bit (b : Bool) : Hom (constant Unit) (constant Bool) where
  obj _ _ := b
  comm _ _ := rfl

/-- Every index is feasible on both sides, but the two interfaces never match. -/
theorem join_projections_not_sufficient :
    ∃ (P Q T : Chart.{0,0} ℕ) (f : Hom P T) (g : Hom Q T),
      ∀ s, P.Feasible s ∧ Q.Feasible s ∧ ¬ (join f g).Feasible s := by
  refine ⟨constant Unit, constant Unit, constant Bool, bit false, bit true, ?_⟩
  intro s
  refine ⟨⟨()⟩, ⟨()⟩, ?_⟩
  rintro ⟨a⟩
  have impossible : false = true := a.property
  cases impossible

end Witness.Chart

#print axioms Witness.Chart.join_square
#print axioms Witness.Chart.join_lift_left
#print axioms Witness.Chart.join_lift_right
#print axioms Witness.Chart.join_hom_ext
#print axioms Witness.Chart.join_universal
#print axioms Witness.Chart.join_separated
#print axioms Witness.Chart.join_feasible_iff
#print axioms Witness.Chart.join_feasible_projections
#print axioms Witness.Chart.join_projections_not_sufficient
