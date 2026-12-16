import Trade.NatOps
import Trade.AuditOptimal

noncomputable section
namespace NatOps
open Witness AuditError IntervalCost

variable {B : Type} [Preorder B] (P Q : Chart.{0,0} B)

abbrev Family := ∀ i, Op (P.Obj i) (Q.Obj i)

variable {P Q}

/-- The only data visible to an observer are functions and their pullbacks. -/
def Commutes (T : Family P Q) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j) (g : Q.Obj i → ℕ) (x : P.Obj j),
    (T i).act g (P.res h x) = (T j).act (g ∘ Q.res h) x

def encode (f : ∀ i, P.Obj i → Q.Obj i) : Family P Q :=
  fun i => pull (f i)

def decode [∀ i, Finite (Q.Obj i)] (T : Family P Q) (i : B) :=
  (T i).point

theorem decode_encode [∀ i, Finite (Q.Obj i)] (f : ∀ i, P.Obj i → Q.Obj i) :
    decode (encode (P := P) (Q := Q) f) = f :=
  funext fun i => dual.left_inv (f i)

theorem encode_decode [∀ i, Finite (Q.Obj i)] (T : Family P Q) :
    encode (P := P) (Q := Q) (decode T) = T :=
  funext fun i => dual.right_inv (T i)

def chartDual (P Q : Chart.{0,0} B) [∀ i, Finite (Q.Obj i)] :
    Chart.Hom P Q ≃ {T : Family P Q // Commutes T} where
  toFun f := ⟨encode f.obj, fun _ _ h g x => congrArg g (f.comm h x)⟩
  invFun T :=
    { obj := decode T.val
      comm := by
        intro i j h x
        apply separate
        intro g
        exact ((T.val i).read g (P.res h x)).symm.trans
          ((T.property h g x).trans ((T.val j).read (g ∘ Q.res h) x)) }
  left_inv f := Chart.Hom.ext fun i x =>
    congrFun (congrFun (decode_encode (P := P) (Q := Q) f.obj) i) x
  right_inv T := Subtype.ext (encode_decode T.val)

def Test (q : Gauge Q) (i : B) (g : Q.Obj i → ℕ) : Prop :=
  ∀ x y, Nat.dist (g x) (g y) ≤ q.d i x y

theorem gauge_iff (q : Gauge Q) (i : B) (x y : Q.Obj i) (k : ℕ) :
    q.d i x y ≤ k ↔ ∀ g, Test q i g → Nat.dist (g x) (g y) ≤ k := by
  refine ⟨fun h _ hg => (hg x y).trans h, ?_⟩
  intro all
  have ok : Test q i (q.d i x) := by
    intro a b
    have ha := q.tri i x a b
    have hb := q.tri i x b a
    rw [q.symm i b a] at hb
    unfold Nat.dist
    omega
  simpa only [q.self, Nat.dist_zero_left] using all _ ok

/-- A budget for the failure of commutation on all nonexpanding measurements. -/
def Budget (q : Gauge Q) (T : Family P Q) {i j : B} (h : i ≤ j) (k : ℕ) :=
  ∀ g, Test q i g → ∀ x : P.Obj j,
    Nat.dist ((T i).act g (P.res h x)) ((T j).act (g ∘ Q.res h) x) ≤ k

theorem budget_iff [∀ i, Finite (Q.Obj i)] (q : Gauge Q)
    (T : Family P Q) {i j : B} (h : i ≤ j) (k : ℕ) :
    Budget q T h k ↔ ∀ x : P.Obj j,
      q.d i (decode T i (P.res h x)) (Q.res h (decode T j x)) ≤ k := by
  unfold Budget decode
  constructor
  · intro a x
    apply (gauge_iff q i _ _ k).mpr
    intro g hg
    simpa only [Op.read, Function.comp_apply] using a g hg x
  · intro a g hg x
    rw [Op.read, Op.read, Function.comp_apply]
    exact (hg _ _).trans (a x)

variable (E : B → B → Prop) (w : B → B → ℕ)

def Guaranteed {s t : B} (st : s ≤ t) (k : ℕ) : Prop :=
  ∀ (P Q : Chart.{0,0} B) [∀ i, Finite (P.Obj i)] [∀ i, Finite (Q.Obj i)]
    (q : Gauge Q) (T : Family P Q),
    (∀ ⦃i j⦄ (h : i ≤ j), E i j → Budget q T h (w i j)) → Budget q T st k

theorem equivalent {s t : B} (st : s ≤ t) (k : ℕ) :
    Guaranteed E w st k ↔ CanBound E w st k := by
  constructor
  · intro guar P Q _ _ q f ok
    let T := encode (P := P) (Q := Q) f
    have eq : decode T = f := decode_encode f
    have block : ∀ ⦃i j⦄ (h : i ≤ j), E i j → Budget q T h (w i j) := by
      intro i j h e
      rw [budget_iff, eq]
      exact ok h e
    have result := (budget_iff q T st k).mp (guar P Q q T block)
    rwa [eq] at result
  · intro bound P Q _ _ q T ok
    apply (budget_iff q T st k).mpr
    apply bound P Q q (decode T)
    intro i j h e
    exact (budget_iff q T h (w i j)).mp (ok h e)

theorem optimal_cost {s t : B} (st : s ≤ t) (k : ℕ) :
    Guaranteed E w st k ↔ ∃ n ≤ k, Walk E w s t s t n :=
  (equivalent E w st k).trans (AuditError.optimal E w s t k st)

end NatOps
#print axioms NatOps.decode_encode
#print axioms NatOps.encode_decode
#print axioms NatOps.chartDual
#print axioms NatOps.gauge_iff
#print axioms NatOps.budget_iff
#print axioms NatOps.equivalent
#print axioms NatOps.optimal_cost
