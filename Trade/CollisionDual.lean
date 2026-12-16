import Trade.Collision
import Trade.OperatorAudit

noncomputable section
namespace Collision
open NatOps Witness
open scoped Classical

variable {X Y : Type*}

/-- A row of an additive measurement. -/
def row (T : Op X Y) (x : X) : (Y → ℕ) →+ ℕ where
  toFun g := T.act g x
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl

theorem row_one (T : Op X Y) (x : X) : row T x 1 = 1 :=
  congrFun T.unit x

theorem two_iff (T : Op X Y) (x : X) :
    distinct (row T x) 2 ∅ = 0 ↔ ∃ y, ∀ g, T.act g x = g y := by
  rw [support_iff _ 1]
  constructor
  · rintro ⟨s, h, spec⟩
    have eq := spec 1
    rw [row_one] at eq
    have card : s.card = 1 := by
      by_contra ne
      have e : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [e] at eq
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp card
    have one : row T x (delta y) = 1 := by simpa using eq.symm
    refine ⟨y, fun g => ?_⟩
    change row T x g = _
    simpa only [Finset.sum_singleton, one, mul_one] using spec g
  · rintro ⟨y, h⟩
    refine ⟨{y}, by simp, fun g => ?_⟩
    have read (f) : row T x f = f y := h f
    simp [read, delta]

def Pass (T : Op X Y) : Prop := ∀ x, distinct (row T x) 2 ∅ = 0

theorem pull_pass (f : X → Y) : Pass (pull f) :=
  fun x => (two_iff _ _).mpr ⟨f x, fun _ => rfl⟩

theorem finite_pass [Finite Y] (T : Op X Y) : Pass T :=
  fun x => (two_iff _ _).mpr (T.at_point x)

def point (T : Op X Y) (h : Pass T) (x : X) : Y :=
  Classical.choose ((two_iff T x).mp (h x))

theorem read (T : Op X Y) (h : Pass T) (g : Y → ℕ) (x : X) :
    T.act g x = g (point T h x) :=
  Classical.choose_spec ((two_iff T x).mp (h x)) g

def opDual : (X → Y) ≃ {T : Op X Y // Pass T} where
  toFun f := ⟨pull f, pull_pass f⟩
  invFun T := point T.val T.property
  left_inv f := funext fun x => separate fun g => (read _ (pull_pass f) g x).symm
  right_inv T := Subtype.ext (Op.ext fun g x => (read _ T.property g x).symm)

variable {B : Type} [Preorder B] (P Q : Chart.{0,0} B)

/-- No restrictions on the cardinalities of the source or target layers. -/
def chartDual : Chart.Hom P Q ≃
    {T : Family P Q // Commutes T ∧ ∀ i, Pass (T i)} where
  toFun f := ⟨encode f.obj, (fun _ _ h g x => congrArg g (f.comm h x)), fun i => pull_pass (f.obj i)⟩
  invFun T :=
    { obj := fun i => point (T.val i) (T.property.2 i)
      comm := by
        intro i j h x
        apply separate
        intro g
        exact (read _ (T.property.2 i) g (P.res h x)).symm.trans
          ((T.property.1 h g x).trans (read _ (T.property.2 j) (g ∘ Q.res h) x)) }
  left_inv f := Chart.Hom.ext fun i x => congrFun (opDual.left_inv (f.obj i)) x
  right_inv T := Subtype.ext (funext fun i =>
    Op.ext fun g x => (read _ (T.property.2 i) g x).symm)

variable {P Q}
theorem cost_iff (q : AuditError.Gauge Q) (T : Family P Q)
    (ok : ∀ i, Pass (T i)) {i j : B} (h : i ≤ j) (k : ℕ) :
    Budget q T h k ↔ ∀ x : P.Obj j,
      q.d i (point (T i) (ok i) (P.res h x)) (Q.res h (point (T j) (ok j) x)) ≤ k := by
  unfold Budget
  constructor
  · intro b x
    apply (gauge_iff q i _ _ k).mpr
    intro g hg
    have d := b g hg x
    rwa [read _ (ok i), read _ (ok j), Function.comp_apply] at d
  · intro a g hg x
    rw [read _ (ok i), read _ (ok j), Function.comp_apply]
    exact (hg _ _).trans (a x)

end Collision
#print axioms Collision.row_one
#print axioms Collision.two_iff
#print axioms Collision.pull_pass
#print axioms Collision.finite_pass
#print axioms Collision.opDual
#print axioms Collision.chartDual
#print axioms Collision.cost_iff
