import Mathlib.Order.Basic
import Mathlib.Logic.Equiv.Defs

namespace Witness
universe u v w

/-- Objects at an index are actual witnesses; moving towards smaller indices forgets tests. -/
structure Chart (B : Type u) [Preorder B] where
  Obj : B → Type v
  res : ∀ {s t : B}, s ≤ t → Obj t → Obj s
  ident : ∀ {s : B} (x : Obj s), res le_rfl x = x
  comp : ∀ {r s t : B} (h : r ≤ s) (k : s ≤ t) (x : Obj t),
    res h (res k x) = res (h.trans k) x

namespace Chart
variable {B : Type u} [Preorder B] (P : Chart.{u,v} B)

def Feasible (s : B) : Prop := Nonempty (P.Obj s)

def Separated (visible : B → Prop) : Prop :=
  ∀ s (x y : P.Obj s), (∀ t (h : t ≤ s), visible t → P.res h x = P.res h y) → x = y

structure Iso (Q : Chart.{u,w} B) where
  atObj : ∀ s, P.Obj s ≃ Q.Obj s
  natural : ∀ {s t} (h : s ≤ t) (x : P.Obj t),
    atObj s (P.res h x) = Q.res h (atObj t x)

theorem down {s t : B} (h : s ≤ t) (a : P.Feasible t) : P.Feasible s :=
  a.map (P.res h)

end Chart
end Witness

namespace Witness.Chart
universe u v w z
variable {B : Type u} [Preorder B]
structure Hom (P : Chart.{u,v} B) (Q : Chart.{u,w} B) where
  obj : ∀ s, P.Obj s → Q.Obj s
  comm : ∀ {s t} (h : s ≤ t) (x : P.Obj t),
    obj s (P.res h x) = Q.res h (obj t x)

namespace Hom
variable {P : Chart.{u,v} B} {Q : Chart.{u,w} B} {T : Chart.{u,z} B}

def identity (P : Chart.{u,v} B) : Hom P P where
  obj _ := id
  comm _ _ := rfl

def thenMap (f : Hom P Q) (g : Hom Q T) : Hom P T where
  obj s x := g.obj s (f.obj s x)
  comm h x := by rw [f.comm h x,g.comm]

theorem ext {f g : Hom P Q} (h : ∀ s x, f.obj s x = g.obj s x) : f = g := by
  have e : f.obj = g.obj := funext fun s => funext (h s)
  cases f; cases g
  cases e
  rfl

end Hom
end Witness.Chart
#print axioms Witness.Chart.down
#print axioms Witness.Chart.Hom.ext
