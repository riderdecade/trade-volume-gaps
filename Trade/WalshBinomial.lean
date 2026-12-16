import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open Finset
open scoped symmDiff

/-!
# Finite sign sums with no second or fourth correlations

Averaging the two products ∏ (1 ± zᵢ uᵢ) removes all odd moments.
Under the vanishing hypotheses there can be at most one constant
product of six or eight signs. Splitting the negative set of z along that
relation gives the two binomial factors in the final sum.
-/

namespace BinaryWalsh

/-- Sum over sign patterns, scaled to denominator 2^m. For s = ±1 the
factor 1 + s * (-1)^i doubles the weight for the required parity, and
vanishes for the opposite parity. The unconstrained case uses r = s = 0. -/
def signNumerator (m r : ℕ) (s : ℤ) : ℤ :=
  ∑ i ∈ range (r + 1), ∑ j ∈ range (m - r + 1),
    (r.choose i : ℤ) * ((m - r).choose j : ℤ) *
      (|(m : ℤ) - 2 * (i + j : ℕ)| * (1 + s * (-1) ^ i))

/-- Exact integer numerators with common denominator 2^m in each row. -/
theorem signNumerator_table :
    signNumerator 1 0 0 = 2 ∧
    signNumerator 2 0 0 = 4 ∧
    signNumerator 3 0 0 = 12 ∧
    signNumerator 4 0 0 = 24 ∧
    signNumerator 5 0 0 = 60 ∧
    signNumerator 6 0 0 = 120 ∧
    signNumerator 7 0 0 = 280 ∧
    signNumerator 8 0 0 = 560 ∧
    signNumerator 6 6 1 = 144 ∧
    signNumerator 6 6 (-1) = 96 ∧
    signNumerator 7 6 1 = 288 ∧
    signNumerator 7 6 (-1) = 272 ∧
    signNumerator 8 6 1 = 576 ∧
    signNumerator 8 6 (-1) = 544 ∧
    signNumerator 8 8 1 = 480 ∧
    signNumerator 8 8 (-1) = 640 := by
  decide +kernel

theorem signNumerator_gap {m r : ℕ} {s : ℤ} (hm : 1 ≤ m) (hm' : m ≤ 8)
    (hr : r ≤ m) (hs : (r = 0 ∧ s = 0) ∨ ((r = 6 ∨ r = 8) ∧ (s = 1 ∨ s = -1)))
    (hlt : (signNumerator m r s : ℚ) / 2 ^ m < 2) :
    ∃ j : ℕ, (signNumerator m r s : ℚ) / 2 ^ m = 2 - (1 / 2 : ℚ) ^ j := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q⟩ := signNumerator_table
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  all_goals
    interval_cases m <;>
      norm_num only [a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q] at hlt
  all_goals norm_num only [a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q]
  all_goals first | use 0; norm_num; done | use 1; norm_num; done | use 3; norm_num

variable {I X : Type*}

/-- Group subsets by their cardinality. -/
theorem weight_powerset (S : Finset I) (w : ℕ → ℚ) :
    (∑ T ∈ S.powerset, w T.card) =
      ∑ i ∈ range (S.card + 1), (S.card.choose i : ℚ) * w i := by
  rw [powerset_card_disjiUnion]
  erw [sum_disjiUnion]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _ ∈ powersetCard i S, w i := sum_congr rfl fun T hT =>
      congrArg w (mem_powersetCard.mp hT).2
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Choose negative coordinates independently inside and outside R. -/
theorem weight_split [DecidableEq I] (S R : Finset I) (hR : R ⊆ S) (w : ℕ → ℕ → ℚ) :
    (∑ T ∈ S.powerset, w T.card (R ∩ T).card) =
      ∑ A ∈ R.powerset, ∑ B ∈ (S \ R).powerset, w (A.card + B.card) A.card := by
  rw [← sum_product']
  have decomp : ∀ T ⊆ S, (R ∩ T, T \ R) ∈ R.powerset ×ˢ (S \ R).powerset := by
    intro T hT
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,
      mem_powerset.mpr (sdiff_subset_sdiff hT (Subset.refl _))⟩
  refine sum_bij' (fun T _ => (R ∩ T, T \ R)) (fun p _ => p.1 ∪ p.2)
    (fun T hT => decomp T (mem_powerset.mp hT)) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hAB
    simp only [mem_product, mem_powerset] at hAB ⊢
    exact union_subset (hAB.1.trans hR) (hAB.2.trans sdiff_subset)
  · intro T _
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨A, B⟩ hAB
    simp only [mem_product, mem_powerset] at hAB
    apply Prod.ext <;> ext i
    all_goals
      have hA : i ∈ A → i ∈ R := fun hi => hAB.1 hi
      have hB : i ∈ B → i ∉ R := fun hi => (mem_sdiff.mp (hAB.2 hi)).2
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
  · intro T _
    dsimp only
    congr 1
    rw [inter_comm, add_comm, card_sdiff_add_card_inter]

/-- Hamming-weight evaluation of the signed average, before division by 2^m. -/
theorem weight_eq_signNumerator [DecidableEq I] (S R : Finset I) (hR : R ⊆ S) (s : ℤ) :
    (∑ T ∈ S.powerset, |(S.card : ℚ) - 2 * T.card| *
        (1 + (s : ℚ) * (-1) ^ (R ∩ T).card)) = (signNumerator S.card R.card s : ℚ) := by
  let w (a b : ℕ) : ℚ := |(S.card : ℚ) - 2 * a| * (1 + (s : ℚ) * (-1) ^ b)
  rw [weight_split S R hR w, weight_powerset R (fun a =>
    ∑ B ∈ (S \ R).powerset, w (a + B.card) a)]
  unfold signNumerator
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [weight_powerset (S \ R) (fun b => w (i + b) i), card_sdiff_of_subset hR, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp [w]
  push_cast
  ring

section
variable [DecidableEq I]

/-- Sign pattern with negative set T. -/
def pattern (T : Finset I) (i : I) : ℚ := if i ∈ T then -1 else 1

/-- On sign vectors v this is 2^|S| times the indicator of the pattern T. -/
def patternWeight (S T : Finset I) (v : I → ℚ) : ℚ :=
  ∏ i ∈ S, (1 + pattern T i * v i)

theorem pattern_product (R T : Finset I) :
    (∏ i ∈ R, pattern T i) = (-1 : ℚ) ^ (R ∩ T).card := by
  simp only [pattern, prod_ite, filter_mem_eq_inter, prod_const, one_pow, mul_one]

theorem pattern_sum (S : Finset I) (v : I → ℚ) (hv : ∀ i ∈ S, v i = 1 ∨ v i = -1) :
    (∑ T ∈ S.powerset, |(S.card : ℚ) - 2 * T.card| * patternWeight S T v) =
      2 ^ S.card * |∑ i ∈ S, v i| := by
  let N := S.filter fun i => v i = -1
  have hN : N ⊆ S := filter_subset _ _
  rw [sum_eq_single_of_mem N (mem_powerset.mpr hN)]
  · have hw : patternWeight S N v = 2 ^ S.card := by
      unfold patternWeight
      rw [← prod_const]
      refine prod_congr rfl fun i hi => ?_
      rcases hv i hi with h | h <;> norm_num [pattern, N, hi, h]
    have hsum : ∑ i ∈ S, v i = (S.card : ℚ) - 2 * N.card := by
      calc
        _ = ∑ i ∈ S, ((1 : ℚ) - 2 * (if v i = -1 then (1 : ℚ) else 0)) := by
          refine sum_congr rfl fun i hi => ?_
          rcases hv i hi with h | h <;> norm_num [h]
        _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
    rw [hw, hsum, mul_comm]
  · intro T hT hn
    have hex : ∃ i ∈ S, 1 + pattern T i * v i = 0 := by
      by_contra! h
      apply hn
      ext i
      by_cases hi : i ∈ S
      · have he := h i hi
        by_cases hit : i ∈ T <;> rcases hv i hi with e | e <;>
          norm_num [pattern, hit, e] at he <;> norm_num [N, hi, hit, e]
      · have hit : i ∉ T := fun hit => hi (mem_powerset.mp hT hit)
        simp [N, hi, hit]
    obtain ⟨i, hi, he⟩ := hex
    exact mul_eq_zero_of_right _ (prod_eq_zero hi he)

variable [Fintype X]

/-- Unnormalized moment after averaging over the common overall sign. -/
def evenMoment (u : I → X → ℚ) (R : Finset I) : ℚ :=
  ((1 + (-1) ^ R.card) / 2) * ∑ x, ∏ i ∈ R, u i x

theorem pattern_moments (S T : Finset I) (u : I → X → ℚ) :
    (∑ x, (patternWeight S T (fun i => u i x) +
        patternWeight S T (fun i => -u i x)) / 2) =
    ∑ R ∈ S.powerset, (-1 : ℚ) ^ (R ∩ T).card * evenMoment u R := by
  simp only [patternWeight, prod_one_add, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  unfold evenMoment
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_neg, pattern_product]
  ring

theorem pattern_counts (S R : Finset I) (hR : R ⊆ S) (s : ℤ) (u : I → X → ℚ)
    (hM : ∀ A ⊆ S, evenMoment u A =
      (if A = ∅ then (Fintype.card X : ℚ) else 0) +
      (if A = R then (s : ℚ) * Fintype.card X else 0)) (T : Finset I) :
    (∑ x, (patternWeight S T (fun i => u i x) +
        patternWeight S T (fun i => -u i x)) / 2) =
    (1 + (s : ℚ) * (-1) ^ (R ∩ T).card) * Fintype.card X := by
  rw [pattern_moments]
  have aux := mem_powerset.mpr hR
  calc
    _ = ∑ A ∈ S.powerset, ((-1 : ℚ) ^ (A ∩ T).card *
          (if A = ∅ then (Fintype.card X : ℚ) else 0) +
          (-1 : ℚ) ^ (A ∩ T).card * (if A = R then (s : ℚ) * Fintype.card X else 0)) := by
      refine sum_congr rfl fun A hA => ?_
      rw [hM A (mem_powerset.mp hA), mul_add]
    _ = _ := by
      simp [sum_add_distrib, mul_ite, aux]
      ring

/-- A single relation suffices to specify the mean absolute sum.
Taking R = ∅ and s = 0 includes the case with no relation. -/
theorem mean_eq_signNumerator [Nonempty X] (S R : Finset I) (hR : R ⊆ S) (s : ℤ)
    (u : I → X → ℚ) (hu : ∀ i ∈ S, ∀ x, u i x = 1 ∨ u i x = -1)
    (hM : ∀ A ⊆ S, evenMoment u A =
      (if A = ∅ then (Fintype.card X : ℚ) else 0) +
      (if A = R then (s : ℚ) * Fintype.card X else 0)) :
    (∑ x, |∑ i ∈ S, u i x|) / (Fintype.card X : ℚ) =
    (signNumerator S.card R.card s : ℚ) / 2 ^ S.card := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm _ (2 ^ S.card), mul_sum, ← weight_eq_signNumerator S R hR s, sum_mul]
  calc
    _ = ∑ x, ∑ T ∈ S.powerset, |(S.card : ℚ) - 2 * T.card| *
          ((patternWeight S T (fun i => u i x) +
            patternWeight S T (fun i => -u i x)) / 2) := by
      refine sum_congr rfl fun x _ => ?_
      have hneg : ∀ i ∈ S, -u i x = 1 ∨ -u i x = -1 := by
        intro i hi
        rcases hu i hi x with h | h <;> simp [h]
      simp only [div_eq_mul_inv, ← mul_assoc, mul_add, ← sum_mul, sum_add_distrib]
      rw [pattern_sum S _ (fun i hi => hu i hi x), pattern_sum S _ hneg,
        sum_neg_distrib, abs_neg]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, pattern_counts S R hR s u hM, mul_assoc]

/-- The symmetric difference of two distinct long relations is short. -/
theorem short_symmDiff {S A B : Finset I} (hm : S.card ≤ 8)
    (hA : A ⊆ S) (hB : B ⊆ S) (ha : A.card = 6 ∨ A.card = 8)
    (hb : B.card = 6 ∨ B.card = 8) (hne : A ≠ B) :
    (A ∆ B).card = 2 ∨ (A ∆ B).card = 4 := by
  have hu := card_le_card (union_subset hA hB)
  have hsum := card_union_add_card_inter A B
  have hpos := card_pos.mpr (symmDiff_nonempty.mpr hne)
  have he : A ∆ B = (A ∪ B) \ (A ∩ B) := symmDiff_eq_sup_sdiff_inf A B
  rw [he, card_sdiff_of_subset inter_subset_union] at hpos ⊢
  omega

theorem pattern_symmDiff_product (A B : Finset I) (v : I → ℚ)
    (hv : ∀ i ∈ A, v i = 1 ∨ v i = -1) :
    (∏ i ∈ A ∆ B, v i) = (∏ i ∈ A, v i) * ∏ i ∈ B, v i := by
  have he : A ∆ B = (A ∪ B) \ (A ∩ B) := symmDiff_eq_sup_sdiff_inf A B
  have hs : (∏ i ∈ A ∩ B, v i * v i) = 1 := by
    refine prod_eq_one fun i hi => ?_
    rcases hv i (mem_inter.mp hi).1 with e | e <;> simp [e]
  have hm : (∏ i ∈ (A ∪ B) \ (A ∩ B), v i) * ∏ i ∈ A ∩ B, v i =
      ∏ i ∈ A ∪ B, v i := prod_sdiff inter_subset_union
  rw [he, ← prod_union_inter, ← hm, mul_assoc, ← prod_mul_distrib, hs, mul_one]

/-- Two distinct long constant products would give a nonzero short moment. -/
theorem large_product_unique [Nonempty X] {S A B : Finset I} (hm : S.card ≤ 8)
    {u : I → X → ℚ} (hu : ∀ i ∈ S, ∀ x, u i x = 1 ∨ u i x = -1)
    (hsmall : ∀ T ⊆ S, T.card = 2 ∨ T.card = 4 → (∑ x, ∏ i ∈ T, u i x) = 0)
    (hA : A ⊆ S) (hB : B ⊆ S) (ha : A.card = 6 ∨ A.card = 8)
    (hb : B.card = 6 ∨ B.card = 8) {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hp : ∀ x, (∏ i ∈ A, u i x) = (s : ℚ)) (hq : ∀ x, (∏ i ∈ B, u i x) = (t : ℚ)) :
    A = B := by
  by_contra hne
  have hzero := hsmall (A ∆ B) (symmDiff_subset_union.trans (union_subset hA hB))
    (short_symmDiff hm hA hB ha hb hne)
  have he (x : X) : (∏ i ∈ A ∆ B, u i x) = (s : ℚ) * t := by
    rw [pattern_symmDiff_product A B _ (fun i hi => hu i (hA hi) x), hp, hq]
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hzero
  have hx : (Fintype.card X : ℚ) ≠ 0 := by positivity
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [hx] at hzero

end

section
variable [Fintype X]

theorem evenMoment_empty (u : I → X → ℚ) :
    evenMoment u ∅ = Fintype.card X := by
  norm_num [evenMoment]

theorem evenMoment_nonzero {S A : Finset I} (hm : S.card ≤ 8) {u : I → X → ℚ}
    (hsmall : ∀ T ⊆ S, T.card = 2 ∨ T.card = 4 → (∑ x, ∏ i ∈ T, u i x) = 0)
    (hlarge : ∀ T ⊆ S, T.card = 6 ∨ T.card = 8 → (∑ x, ∏ i ∈ T, u i x) = 0 ∨
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, (∏ i ∈ T, u i x) = (s : ℚ))
    (hA : A ⊆ S) (ha : A ≠ ∅) (hne : evenMoment u A ≠ 0) :
    (A.card = 6 ∨ A.card = 8) ∧
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (∀ x, (∏ i ∈ A, u i x) = (s : ℚ)) ∧
      evenMoment u A = (s : ℚ) * Fintype.card X := by
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr ha)
  have hle := card_le_card hA
  have he : Even A.card := by
    rcases Nat.even_or_odd A.card with he | ho
    · exact he
    · exact False.elim (hne (by simp [evenMoment, ho.neg_one_pow]))
  have heq : evenMoment u A = ∑ x, ∏ i ∈ A, u i x := by
    norm_num [evenMoment, he.neg_one_pow]
  have hn : ¬ (A.card = 2 ∨ A.card = 4) := fun h => hne (heq.trans (hsmall _ hA h))
  have hev := Nat.even_iff.mp he
  have hbig : A.card = 6 ∨ A.card = 8 := by omega
  refine ⟨hbig, ?_⟩
  rcases hlarge _ hA hbig with hz | ⟨s, hs, hp⟩
  · exact False.elim (hne (heq.trans hz))
  · refine ⟨s, hs, hp, ?_⟩
    rw [heq]
    simp only [hp, sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- For up to eight signs with zero two- and four-fold moments, and every
six- or eight-fold product either balanced or constant, the mean
absolute sum satisfies the gap conclusion whenever it is below 2. -/
theorem small_sign_gap [Nonempty X] (S : Finset I) (u : I → X → ℚ)
    (hm : 1 ≤ S.card) (hm' : S.card ≤ 8)
    (hu : ∀ i ∈ S, ∀ x, u i x = 1 ∨ u i x = -1)
    (hsmall : ∀ T ⊆ S, T.card = 2 ∨ T.card = 4 → (∑ x, ∏ i ∈ T, u i x) = 0)
    (hlarge : ∀ T ⊆ S, T.card = 6 ∨ T.card = 8 → (∑ x, ∏ i ∈ T, u i x) = 0 ∨
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, (∏ i ∈ T, u i x) = (s : ℚ))
    (hlt : (∑ x, |∑ i ∈ S, u i x|) / (Fintype.card X : ℚ) < 2) :
    ∃ j : ℕ, (∑ x, |∑ i ∈ S, u i x|) / (Fintype.card X : ℚ) = 2 - (1 / 2 : ℚ) ^ j := by
  classical
  by_cases hex : ∃ R ⊆ S, R ≠ ∅ ∧ evenMoment u R ≠ 0
  · obtain ⟨R, hR, hr, hn⟩ := hex
    obtain ⟨hc, s, hs, hp, he⟩ := evenMoment_nonzero hm' hsmall hlarge hR hr hn
    have hmom : ∀ A ⊆ S, evenMoment u A =
        (if A = ∅ then (Fintype.card X : ℚ) else 0) +
        (if A = R then (s : ℚ) * Fintype.card X else 0) := by
      intro A hA
      by_cases ha : A = ∅
      · simp [ha, evenMoment_empty, Ne.symm hr]
      by_cases heq : A = R
      · simp [heq, hr, he]
      rw [ite_eq_right ha, ite_eq_right heq, add_zero]
      by_contra hn'
      obtain ⟨hc', t, ht, hp', _⟩ := evenMoment_nonzero hm' hsmall hlarge hA ha hn'
      exact heq (large_product_unique hm' hu hsmall hA hR hc' hc ht hs hp' hp)
    rw [mean_eq_signNumerator S R hR s u hu hmom] at hlt ⊢
    exact signNumerator_gap hm hm' (card_le_card hR) (.inr ⟨hc, hs⟩) hlt
  · have hR : (∅ : Finset I) ⊆ S := empty_subset _
    have hmom : ∀ A ⊆ S, evenMoment u A =
        (if A = ∅ then (Fintype.card X : ℚ) else 0) +
        (if A = ∅ then ((0 : ℤ) : ℚ) * Fintype.card X else 0) := by
      intro A hA
      by_cases ha : A = ∅
      · simp [ha, evenMoment_empty]
      have hz : evenMoment u A = 0 := by
        by_contra he
        exact hex ⟨A, hA, ha, he⟩
      simp [ha, hz]
    rw [mean_eq_signNumerator S ∅ hR 0 u hu hmom] at hlt ⊢
    exact signNumerator_gap hm hm' (card_le_card hR) (.inl ⟨rfl, rfl⟩) hlt

end
end BinaryWalsh
#print axioms BinaryWalsh.signNumerator_table
#print axioms BinaryWalsh.signNumerator_gap
#print axioms BinaryWalsh.weight_powerset
#print axioms BinaryWalsh.weight_split
#print axioms BinaryWalsh.weight_eq_signNumerator
#print axioms BinaryWalsh.pattern_product
#print axioms BinaryWalsh.pattern_sum
#print axioms BinaryWalsh.pattern_moments
#print axioms BinaryWalsh.pattern_counts
#print axioms BinaryWalsh.mean_eq_signNumerator
#print axioms BinaryWalsh.short_symmDiff
#print axioms BinaryWalsh.pattern_symmDiff_product
#print axioms BinaryWalsh.large_product_unique
#print axioms BinaryWalsh.evenMoment_empty
#print axioms BinaryWalsh.evenMoment_nonzero
#print axioms BinaryWalsh.small_sign_gap
