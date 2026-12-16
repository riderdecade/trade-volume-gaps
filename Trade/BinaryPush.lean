import Trade.WalshBasic
import Trade.TradeReduction

/-! Encode binary questions by their answer vector, and push a signed difference
of counting laws to the binary vector space. The input set can be infinite. -/

noncomputable section
open scoped Classical
namespace BinaryWalsh
open Collision NatOps

variable {I Y : Type} (q : I → Y → Bool) (T U : (Y → ℕ) →+ ℕ)

def answerCode (y : Y) : I → F := fun i => if q i y then 1 else 0

theorem answerCode_injective (sep : Separates q) : Function.Injective (answerCode q) := by
  intro x y eq
  apply sep
  intro i
  have h := congrFun eq i
  cases hx : q i x <;> cases hy : q i y <;> simp [answerCode, hx, hy] at h ⊢

private theorem partial_sign (p : Module.Dual F (I → F)) (S : Finset I) :
    ∃ v : List I, ∀ y, chi p (∑ i ∈ S, Pi.single i (answerCode q y i)) =
      (Walsh.sign q v y : ℚ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], fun y => by simp [chi, Walsh.sign]⟩
  | @insert i S hi ih =>
    obtain ⟨v, hv⟩ := ih
    by_cases h : p (Pi.single i 1) = 0
    · refine ⟨v, fun y => ?_⟩
      rw [Finset.sum_insert hi, chi_add_right, hv]
      cases e : q i y <;> simp [answerCode, chi, e, h]
    · refine ⟨i :: v, fun y => ?_⟩
      rw [Finset.sum_insert hi, chi_add_right, hv]
      cases e : q i y <;> simp [answerCode, chi, e, h, Walsh.sign]

/-- The list depends on the functional, uniformly over all input points. -/
theorem chi_answerCode [Fintype I] (p : Module.Dual F (I → F)) :
    ∃ v : List I, ∀ y, chi p (answerCode q y) = (Walsh.sign q v y : ℚ) := by
  obtain ⟨v, hv⟩ := partial_sign q p Finset.univ
  exact ⟨v, fun y => by simpa only [Finset.univ_sum_single] using hv y⟩

/-- Colliding codes add their signed coefficients. The spectral grid therefore
does not need separation. Separation is needed for exact mass preservation. -/
def pushTrade (s : Finset Y) (k : ℕ) (x : I → F) : ℚ :=
  ∑ y ∈ s, if answerCode q y = x then
    (((T (delta y) : ℤ) - (U (delta y) : ℤ) : ℤ) : ℚ) / 2^(k+1) else 0

theorem pushTrade_code (s : Finset Y) (k : ℕ) (sep : Separates q) {y : Y} (hy : y ∈ s) :
    pushTrade q T U s k (answerCode q y) =
      (((T (delta y) : ℤ) - (U (delta y) : ℤ) : ℤ) : ℚ) / 2^(k+1) := by
  simp [pushTrade, (answerCode_injective q sep).eq_iff, hy]

theorem pushTrade_outside [DecidableEq (I → F)] (s : Finset Y) (k : ℕ) {x : I → F}
    (hx : x ∉ s.image (answerCode q)) : pushTrade q T U s k x = 0 :=
  Finset.sum_eq_zero fun y hy => ite_eq_right fun e => hx (Finset.mem_image.mpr ⟨y, hy, e⟩)

variable [Fintype I]

theorem W_pushTrade (s : Finset Y) (k : ℕ) (p : Module.Dual F (I → F)) :
    ∃ v : List I, W (pushTrade q T U s k) p =
      ((∑ y ∈ s, Walsh.sign q v y * ((T (delta y) : ℤ) - (U (delta y) : ℤ)) : ℤ) : ℚ) /
        2^(k+1) := by
  obtain ⟨v, hv⟩ := chi_answerCode q p
  refine ⟨v, ?_⟩
  unfold W pushTrade
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_ite_eq, hv, Int.cast_mul, div_eq_mul_inv]
  ring

theorem pushTrade_grid {s : Finset Y} {k : ℕ} (hs : Supported T s) (ht : Supported U s)
    (a : Trade.AgreesOnPositive q T U k) :
    Grid (pushTrade q T U s k) 1 := by
  intro p
  obtain ⟨v, hv⟩ := W_pushTrade q T U s k p
  obtain ⟨z, hz⟩ := Trade.signed_grid_of_positive q T U hs ht a v
  refine ⟨z, ?_⟩
  rw [hv, hz, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, one_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (by decide : (2 : ℚ) ≠ 0))]

theorem pushTrade_mass (s : Finset Y) (k : ℕ) (sep : Separates q) :
    mass (pushTrade q T U s k) =
      ((∑ y ∈ s, ((T (delta y) : ℤ) - (U (delta y) : ℤ)).natAbs : ℕ) : ℚ) / 2^(k+1) := by
  unfold mass
  rw [← Finset.sum_subset (Finset.subset_univ (s.image (answerCode q)))
      (fun x _ hx => by rw [pushTrade_outside q T U s k hx, abs_zero]),
    Finset.sum_image (answerCode_injective q sep).injOn, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  have cast_abs (z : ℤ) : (z.natAbs : ℚ) = |(z : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [pushTrade_code q T U s k sep hy, div_eq_mul_inv, abs_mul, cast_abs,
    abs_of_pos (inv_pos.mpr (pow_pos (by decide : (0 : ℚ) < 2) (k+1)))]

theorem pushTrade_mass_disjoint {s : Finset Y} {k : ℕ} (sep : Separates q)
    (hs : Supported T s) (ht : Supported U s)
    (disj : Disjoint (positiveSupport T s) (positiveSupport U s))
    (a : Trade.AgreesOnPositive q T U k) :
    mass (pushTrade q T U s k) = (T 1 : ℚ) / 2^k := by
  rw [pushTrade_mass q T U s k sep, Trade.absolute_mass_of_positive q T U hs ht disj a,
    Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  exact mul_div_mul_left _ _ (by decide : (2 : ℚ) ≠ 0)

end BinaryWalsh

#print axioms BinaryWalsh.answerCode
#print axioms BinaryWalsh.answerCode_injective
#print axioms BinaryWalsh.chi_answerCode
#print axioms BinaryWalsh.pushTrade
#print axioms BinaryWalsh.pushTrade_code
#print axioms BinaryWalsh.pushTrade_outside
#print axioms BinaryWalsh.W_pushTrade
#print axioms BinaryWalsh.pushTrade_grid
#print axioms BinaryWalsh.pushTrade_mass
#print axioms BinaryWalsh.pushTrade_mass_disjoint
