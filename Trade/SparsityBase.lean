import Trade.CollisionRecovery

noncomputable section
open scoped Classical
namespace Collision
open NatOps

variable {I Y : Type*} (q : I → Y → Bool)

/-- An ordered list of binary observations permits repetitions. -/
def cylinder : List (I × Bool) → Y → ℕ
  | [], _ => 1
  | (i,b) :: w, y => if q i y = b then cylinder w y else 0

def Agrees (T U : (Y → ℕ) →+ ℕ) (k : ℕ) : Prop :=
  ∀ w : List (I × Bool), w.length ≤ k → T (cylinder q w) = U (cylinder q w)

def Separates : Prop := ∀ x y, (∀ i, q i x = q i y) → x = y

theorem total {T U : (Y → ℕ) →+ ℕ} {k} (h : Agrees q T U k) : T 1 = U 1 :=
  h [] (Nat.zero_le _)
end Collision
#print axioms Collision.cylinder
#print axioms Collision.total
