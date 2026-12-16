import Trade.Witness
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Pi

noncomputable section
open scoped Classical
open Witness

namespace NatOps
variable {X Y Z : Type*}

/-- No multiplication, chosen point evaluations, or order structure on maps is required. -/
structure Op (X Y : Type*) where
  act : (Y → ℕ) →+ (X → ℕ)
  unit : act 1 = 1

def pull (f : X → Y) : Op X Y where
  act := { toFun := fun g x => g (f x)
           map_zero' := rfl
           map_add' := fun _ _ => rfl }
  unit := rfl

def delta (y : Y) : Y → ℕ := fun z => if z = y then 1 else 0

theorem separate {x y : Y} (e : ∀ g : Y → ℕ, g x = g y) : x = y := by
  by_contra h
  simpa [delta, h] using e (delta y)

theorem Op.expand [Fintype Y] (T : Op X Y) (g : Y → ℕ) (x : X) :
    T.act g x = ∑ y, g y * T.act (delta y) x := by
  have eq : (∑ y, g y • delta y : Y → ℕ) = g := by
    funext a
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, delta]
    simp
  calc
    _ = T.act (∑ y, g y • delta y) x := by rw [eq]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_id]

theorem Op.at_point [Finite Y] (T : Op X Y) (x : X) :
    ∃ y, ∀ g, T.act g x = g y := by
  let _ := Fintype.ofFinite Y
  let w := fun y => T.act (delta y) x
  have mass : ∑ y, w y = 1 := by
    have a := T.expand 1 x
    rw [T.unit] at a
    simpa [w] using a.symm
  obtain ⟨y, hy, pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ y, w y) ≠ 0 by rw [mass]; exact one_ne_zero)
  have total := Finset.add_sum_erase Finset.univ w hy
  rw [mass] at total
  have wy : w y = 1 := by omega
  have rest : ∑ z ∈ Finset.univ.erase y, w z = 0 := by omega
  refine ⟨y, fun g => ?_⟩
  rw [T.expand, Finset.sum_eq_single_of_mem y hy]
  · change g y * w y = g y
    rw [wy, mul_one]
  · intro z hz hzy
    have le : w z ≤ ∑ i ∈ Finset.univ.erase y, w i :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    change g z * w z = 0
    rw [Nat.eq_zero_of_le_zero (le.trans_eq rest), mul_zero]

def Op.point [Finite Y] (T : Op X Y) (x : X) : Y :=
  Classical.choose (T.at_point x)

theorem Op.read [Finite Y] (T : Op X Y) (g : Y → ℕ) (x : X) :
    T.act g x = g (T.point x) :=
  Classical.choose_spec (T.at_point x) g

theorem Op.ext {S T : Op X Y} (e : ∀ g x, S.act g x = T.act g x) : S = T := by
  have h : S.act = T.act := AddMonoidHom.ext fun g => funext (e g)
  cases S; cases T; cases h
  rfl

def dual [Finite Y] : (X → Y) ≃ Op X Y where
  toFun := pull
  invFun := Op.point
  left_inv f := funext fun x => separate fun g => ((pull f).read g x).symm
  right_inv T := Op.ext fun g x => (T.read g x).symm

theorem Op.mul [Finite Y] (T : Op X Y) (g k : Y → ℕ) :
    T.act (g * k) = T.act g * T.act k := by
  funext x
  rw [T.read, Pi.mul_apply, Pi.mul_apply, T.read, T.read]

end NatOps

#print axioms NatOps.Op.expand
#print axioms NatOps.Op.at_point
#print axioms NatOps.Op.read
#print axioms NatOps.dual
#print axioms NatOps.Op.mul
