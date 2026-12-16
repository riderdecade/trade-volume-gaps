import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rational, unnormalised Walsh transform on finite binary vector spaces. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

abbrev F := ZMod 2

variable {V : Type} [AddCommGroup V] [Module F V]

def chi (p : Module.Dual F V) (x : V) : ℚ :=
  if p x = 0 then 1 else -1

theorem bit (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem sign_add (a b : F) :
    (if a + b = 0 then (1 : ℚ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h : (1 : F) + 1 = 0 := by decide
  rcases bit a with ha | ha <;> rcases bit b with hb | hb <;> simp [ha, hb, h]

theorem chi_add (p q : Module.Dual F V) (x : V) :
    chi (p + q) x = chi p x * chi q x := sign_add (p x) (q x)

theorem chi_add_right (p : Module.Dual F V) (x y : V) :
    chi p (x + y) = chi p x * chi p y := by
  unfold chi
  rw [map_add]
  exact sign_add _ _

theorem add_self (x : V) : x + x = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun a : F => a • x) h

theorem chi_sq (p : Module.Dual F V) (x : V) : chi p x * chi p x = 1 := by
  unfold chi
  split <;> simp

theorem abs_chi (p : Module.Dual F V) (x : V) : |chi p x| = 1 := by
  unfold chi
  split <;> simp

theorem exists_apply_one {p : Module.Dual F V} (hp : p ≠ 0) : ∃ v, p v = 1 := by
  by_contra! h
  exact hp (LinearMap.ext fun x => (bit (p x)).resolve_right (h x))

variable [Fintype V]

def W (f : V → ℚ) (p : Module.Dual F V) : ℚ := ∑ x, f x * chi p x

def mass (f : V → ℚ) : ℚ := ∑ x, |f x|

def Grid (f : V → ℚ) (c : ℚ) : Prop := ∀ p, ∃ z : ℤ, W f p = c * z

theorem abs_W_le_mass (f : V → ℚ) (p : Module.Dual F V) : |W f p| ≤ mass f := by
  unfold W mass
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul, abs_chi])

theorem W_mul_chi (f : V → ℚ) (q p : Module.Dual F V) :
    W (fun x => f x * chi q x) p = W f (p + q) := by
  simp only [W, chi_add, mul_assoc, mul_comm (chi q _)]

theorem card_eq_pow (V : Type) [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank F V := by
  rw [Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem sum_neg_shift {A : Type} [AddCommGroup A] [Fintype A] (g : A → ℚ)
    (v : A) (h : ∀ x, g (x + v) = -g x) : (∑ x, g x) = 0 := by
  have e : (∑ x, g (x + v)) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight v) g
  simp only [h, Finset.sum_neg_distrib] at e
  linarith

theorem sum_chi_eq_zero {p : Module.Dual F V} (hp : p ≠ 0) :
    (∑ x, chi p x) = 0 := by
  obtain ⟨v, hv⟩ := exists_apply_one hp
  refine sum_neg_shift _ v fun x => ?_
  have hneg : chi p v = -1 := by simp [chi, hv]
  simp [chi_add_right, hneg]

theorem orthogonality (p q : Module.Dual F V) :
    (∑ x, chi p x * chi q x) = if p = q then (Fintype.card V : ℚ) else 0 := by
  by_cases h : p = q
  · subst p
    simp [chi_sq]
  have hpq : p + q ≠ 0 := fun he => h (add_right_cancel (he.trans (add_self q).symm))
  simp [h, ← chi_add, sum_chi_eq_zero hpq]

variable [Fintype (Module.Dual F V)]

theorem card_dual (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
    [Fintype (Module.Dual F V)] : Fintype.card (Module.Dual F V) = Fintype.card V := by
  rw [card_eq_pow, card_eq_pow V, Subspace.dual_finrank_eq]

omit [Fintype V] in
theorem sum_dual_chi_eq_zero {x : V} (hx : x ≠ 0) :
    (∑ p : Module.Dual F V, chi p x) = 0 := by
  obtain ⟨q, hq⟩ := Module.Projective.exists_dual_eq_one F hx
  refine sum_neg_shift _ q fun p => ?_
  have hneg : chi q x = -1 := by simp [chi, hq]
  simp [chi_add, hneg]

theorem dual_orthogonality (x y : V) :
    (∑ p : Module.Dual F V, chi p x * chi p y) =
      if x = y then (Fintype.card V : ℚ) else 0 := by
  by_cases h : x = y
  · subst x
    simp [chi_sq, card_dual]
  have hxy : x + y ≠ 0 := fun he => h (add_right_cancel (he.trans (add_self y).symm))
  simp [h, ← chi_add_right, sum_dual_chi_eq_zero hxy]

theorem inverse (f : V → ℚ) (x : V) :
    (∑ p, W f p * chi p x) = (Fintype.card V : ℚ) * f x := by
  simp only [W, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, dual_orthogonality, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq', mul_comm]

/-- Bilinear Parseval identity for the unnormalised transform. -/
theorem parseval_pair (f g : V → ℚ) :
    (∑ p, W f p * W g p) = (Fintype.card V : ℚ) * ∑ x, f x * g x := by
  calc
    _ = ∑ p, ∑ x, W f p * chi p x * g x := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show W g p = ∑ x, g x * chi p x from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, inverse, mul_assoc]

theorem parseval (f : V → ℚ) :
    (∑ p, W f p ^ 2) = (Fintype.card V : ℚ) * ∑ x, f x ^ 2 := by
  simpa only [sq] using parseval_pair f f

/-- A coefficient of the pointwise square is a shifted spectral correlation. -/
theorem square_coeff (f : V → ℚ) (q : Module.Dual F V) :
    (∑ p, W f p * W f (p + q)) = (Fintype.card V : ℚ) * W (fun x => f x ^ 2) q := by
  have h := parseval_pair f (fun x => f x * chi q x)
  simp only [W_mul_chi] at h
  simpa only [W, sq, mul_assoc] using h

end BinaryWalsh
#print axioms BinaryWalsh.bit
#print axioms BinaryWalsh.sign_add
#print axioms BinaryWalsh.chi_add
#print axioms BinaryWalsh.chi_add_right
#print axioms BinaryWalsh.add_self
#print axioms BinaryWalsh.chi_sq
#print axioms BinaryWalsh.abs_chi
#print axioms BinaryWalsh.exists_apply_one
#print axioms BinaryWalsh.abs_W_le_mass
#print axioms BinaryWalsh.W_mul_chi
#print axioms BinaryWalsh.card_eq_pow
#print axioms BinaryWalsh.sum_neg_shift
#print axioms BinaryWalsh.sum_chi_eq_zero
#print axioms BinaryWalsh.orthogonality
#print axioms BinaryWalsh.card_dual
#print axioms BinaryWalsh.sum_dual_chi_eq_zero
#print axioms BinaryWalsh.dual_orthogonality
#print axioms BinaryWalsh.inverse
#print axioms BinaryWalsh.parseval_pair
#print axioms BinaryWalsh.parseval
#print axioms BinaryWalsh.square_coeff
