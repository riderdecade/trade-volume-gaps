import Trade.IntervalCost
import Trade.Witness
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace AuditError

open Witness IntervalCost
open scoped Classical
variable {B : Type} [Preorder B] (E : B → B → Prop) (w : B → B → ℕ)

/-- Integer valued metrics for which every restriction is nonexpanding. -/
structure Gauge (Q : Chart.{0,0} B) where
  d : ∀ i, Q.Obj i → Q.Obj i → ℕ
  self : ∀ i x, d i x x = 0
  separate : ∀ i x y, d i x y = 0 → x = y
  symm : ∀ i x y, d i x y = d i y x
  tri : ∀ i x y z, d i x z ≤ d i x y + d i y z
  shrink : ∀ {i j} (h : i ≤ j) x y, d i (Q.res h x) (Q.res h y) ≤ d j x y

variable {P Q : Chart.{0,0} B} (q : Gauge Q) (f : ∀ i, P.Obj i → Q.Obj i)

def Checks : Prop := ∀ ⦃i j⦄ (h : i ≤ j), E i j → ∀ x : P.Obj j,
    q.d i (f i (P.res h x)) (Q.res h (f j x)) ≤ w i j

def CanBound {s t : B} (st : s ≤ t) (K : ℕ) : Prop :=
  ∀ (P Q : Chart.{0,0} B) [∀ i, Finite (P.Obj i)] [∀ i, Finite (Q.Obj i)]
    (q : Gauge Q) (f : ∀ i, P.Obj i → Q.Obj i), Checks E w q f →
      ∀ x : P.Obj t, q.d s (f s (P.res st x)) (Q.res st (f t x)) ≤ K

theorem bound (ok : Checks E w q f) {s t : B} (st : s ≤ t) {n : ℕ}
    (walk : Walk E w s t s t n) (x : P.Obj t) :
    q.d s (f s (P.res st x)) (Q.res st (f t x)) ≤ n := by
  let mid (a : B) := if h : s ≤ a ∧ a ≤ t then Q.res h.1 (f a (P.res h.2 x))
      else f s (P.res st x)
  have edge {a b : B} (sa : s ≤ a) (ab : a ≤ b) (bt : b ≤ t) (e : E a b) :
      q.d s (mid a) (mid b) ≤ w a b := by
    have h := (q.shrink sa _ _).trans (ok ab e (P.res bt x))
    rw [P.comp,Q.comp] at h
    unfold mid
    rw [dite_eq_left ⟨sa,ab.trans bt⟩,dite_eq_left ⟨sa.trans ab,bt⟩]
    exact h
  have along {a : B} {m : ℕ} (p : Walk E w s t s a m) :
      q.d s (mid s) (mid a) ≤ m := by
    induction p with
    | nil => exact (q.self _ _).le
    | @tail b c r k _ cost ih =>
      apply (q.tri _ _ (mid b) _).trans
      apply Nat.add_le_add ih
      rcases cost with ⟨sb,bc,ct,e,rfl⟩ | ⟨sc,cb,bt,e,rfl⟩
      · exact edge sb bc ct e
      · rw [q.symm]
        exact edge sc cb bt e
  have z := along walk
  unfold mid at z
  rw [dite_eq_left ⟨le_rfl,st⟩,dite_eq_left ⟨st,le_rfl⟩,P.ident,Q.ident] at z
  exact z

theorem of_walk {s t : B} (st : s ≤ t) (K : ℕ) (h : ∃ n ≤ K, Walk E w s t s t n) :
    CanBound E w st K := by
  obtain ⟨n,le,p⟩ := h
  intro P Q _ _ q f ok x
  exact (bound E w q f ok st p x).trans le

end AuditError

#print axioms AuditError.Checks
#print axioms AuditError.CanBound
#print axioms AuditError.bound
#print axioms AuditError.of_walk
