import Trade.WalshBasic
import Trade.WalshBinomial

/-!
# The eight-frequency endgame

Signed characters have zero product average unless their frequencies
sum to zero. The absence of four distinct frequencies summing to zero
thus forces all second and fourth moments in the sign-pattern expansion
to vanish. Higher products are either balanced or constant.
-/

noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V]

theorem signed_chi_product (e : Module.Dual F V → ℚ) (T : Finset (Module.Dual F V)) (x : V) :
    (∏ p ∈ T, e p * chi p x) = (∏ p ∈ T, e p) * chi (∑ p ∈ T, p) x := by
  rw [prod_mul_distrib]
  congr 1
  induction T using Finset.induction_on with
  | empty => simp [chi]
  | insert p T hp ih => rw [prod_insert hp, sum_insert hp, chi_add, ih]

/-- Nonzero sum of every pair or quadruple of distinct frequencies. -/
theorem no_short_relation {S : Finset (Module.Dual F V)}
    (hfour : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → p + q + r ∉ S)
    (T : Finset (Module.Dual F V)) (hT : T ⊆ S) (hc : T.card = 2 ∨ T.card = 4) :
    (∑ p ∈ T, p) ≠ 0 := by
  intro h
  rcases hc with h2 | h4
  · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h2
    rw [sum_pair hpq] at h
    exact hpq (add_right_cancel (h.trans (add_self q).symm))
  · obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := card_eq_four.mp h4
    simp only [sum_insert (by simp [hpq, hpr, hps] : p ∉ ({q, r, s} : Finset _)),
      sum_insert (by simp [hqr, hqs] : q ∉ ({r, s} : Finset _)), sum_pair hrs,
      ← add_assoc] at h
    have he : p + q + r = s := add_right_cancel (h.trans (add_self s).symm)
    apply hfour p (hT (by simp)) q (hT (by simp)) r (hT (by simp)) hpq hpr hqr
    rw [he]
    exact hT (by simp)

variable [Fintype V]

theorem signed_chi_zero (e : Module.Dual F V → ℚ) (T : Finset (Module.Dual F V))
    (hT : (∑ p ∈ T, p) ≠ 0) : (∑ x, ∏ p ∈ T, e p * chi p x) = 0 := by
  simp only [signed_chi_product, ← mul_sum, sum_chi_eq_zero hT, mul_zero]

theorem signed_chi_short (e : Module.Dual F V → ℚ) {S : Finset (Module.Dual F V)}
    (hfour : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → p + q + r ∉ S)
    (T : Finset (Module.Dual F V)) (hT : T ⊆ S) (hc : T.card = 2 ∨ T.card = 4) :
    (∑ x, ∏ p ∈ T, e p * chi p x) = 0 :=
  signed_chi_zero e T (no_short_relation hfour T hT hc)

theorem signed_chi_balanced_or_constant (e : Module.Dual F V → ℚ)
    (T : Finset (Module.Dual F V)) (he : ∀ p ∈ T, |e p| = 1) :
    (∑ x, ∏ p ∈ T, e p * chi p x) = 0 ∨
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, (∏ p ∈ T, e p * chi p x) = (s : ℚ) := by
  by_cases h : (∑ p ∈ T, p) = 0
  · right
    have habs : |∏ p ∈ T, e p| = 1 := (abs_prod T e).trans (prod_eq_one he)
    have hp (x : V) : (∏ p ∈ T, e p * chi p x) = ∏ p ∈ T, e p := by
      rw [signed_chi_product, h]
      simp [chi]
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp habs with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun x => by rw [hp, hpos, Int.cast_one]⟩
    · exact ⟨-1, Or.inr rfl, fun x => by rw [hp, hneg, Int.cast_neg, Int.cast_one]⟩
  · exact Or.inl (signed_chi_zero e T h)

variable [Fintype (Module.Dual F V)]

/-- The absolute sum of the signed characters has mean equal to the mass. -/
theorem signed_chi_mean (f : V → ℚ) (S : Finset (Module.Dual F V))
    (hS : S = univ.filter (fun p => W f p ≠ 0)) :
    (∑ x, |∑ p ∈ S, W f p * chi p x|) / (Fintype.card V : ℚ) = mass f := by
  rw [div_eq_iff (by positivity), mass, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have he : (∑ p ∈ S, W f p * chi p x) = ∑ p, W f p * chi p x := by
    rw [hS]
    exact sum_filter_of_ne fun p _ hn hz => hn (by rw [hz, zero_mul])
  rw [he, inverse, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ Fintype.card V), mul_comm]

/-- The gap for nonempty spectra of size at most eight with no four-term relation. -/
theorem small_spectrum_gap (f : V → ℚ) (S : Finset (Module.Dual F V))
    (hS : S = univ.filter (fun p => W f p ≠ 0)) (hm : 1 ≤ S.card) (hm' : S.card ≤ 8)
    (he : ∀ p ∈ S, |W f p| = 1)
    (hfour : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → p + q + r ∉ S)
    (hlt : mass f < 2) :
    ∃ j : ℕ, mass f = 2 - (1 / 2 : ℚ) ^ j := by
  rw [← signed_chi_mean f S hS] at hlt ⊢
  refine small_sign_gap S (fun p x => W f p * chi p x) hm hm' ?_
    (signed_chi_short (W f) hfour) ?_ hlt
  · intro p hp x
    apply (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp
    rw [abs_mul, abs_chi, he p hp, mul_one]
  · intro T hT _
    exact signed_chi_balanced_or_constant (W f) T fun p hp => he p (hT hp)

end BinaryWalsh
#print axioms BinaryWalsh.signed_chi_product
#print axioms BinaryWalsh.no_short_relation
#print axioms BinaryWalsh.signed_chi_zero
#print axioms BinaryWalsh.signed_chi_short
#print axioms BinaryWalsh.signed_chi_balanced_or_constant
#print axioms BinaryWalsh.signed_chi_mean
#print axioms BinaryWalsh.small_spectrum_gap
