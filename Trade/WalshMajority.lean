import Trade.WalshMoments

/-!
# Strict majority and the lower bound on the number of classes

At each support point the signed inverse transform is positive after
multiplication by f. Each term has the same absolute value, so fewer
than half can be negative. If any two classes can simultaneously
contribute only negative terms, there must be at least five classes.
-/

noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh

section
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem defect_sign (f : V → ℚ) (p : Module.Dual F V) (hp : |W f p| = 1) (x : V) :
    f x * (W f p * chi p x) =
      (1 - 2 * (if bad f p x then (1 : ℚ) else 0)) * |f x| := by
  have h : |f x * (W f p * chi p x)| = |f x| := by
    rw [abs_mul, corrected_abs f p hp, mul_one]
  unfold bad
  rw [mul_assoc]
  split
  · rename_i hn
    rw [abs_of_neg hn] at h
    linarith
  · rename_i hn
    rw [abs_of_nonneg (le_of_not_gt hn)] at h
    simpa using h

variable [Fintype (Module.Dual F V)]

theorem strict_majority (f : V → ℚ) (S : Finset (Module.Dual F V))
    (hS : S = univ.filter (fun p => W f p ≠ 0)) (hu : ∀ p ∈ S, |W f p| = 1)
    (x : V) (hx : f x ≠ 0) :
    2 * (S.filter (fun p => bad f p x)).card < S.card := by
  have hsum : (∑ p ∈ S, W f p * chi p x) = (Fintype.card V : ℚ) * f x := by
    rw [hS, ← inverse]
    exact sum_filter_of_ne fun p _ hn hz => hn (by rw [hz, zero_mul])
  have hc : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < ((S.card : ℚ) - 2 * (S.filter (fun p => bad f p x)).card) * |f x| := by
    calc
      0 < (Fintype.card V : ℚ) * (f x * f x) := mul_pos hc (mul_self_pos.mpr hx)
      _ = ∑ p ∈ S, f x * (W f p * chi p x) := by rw [← mul_sum, hsum]; ring
      _ = ∑ p ∈ S, (1 - 2 * (if bad f p x then (1 : ℚ) else 0)) * |f x| :=
        sum_congr rfl fun p hp => defect_sign f p (hu p hp) x
      _ = _ := by
        rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast sub_pos.mp (pos_of_mul_pos_left hpos (abs_nonneg _))

theorem bad_subset_lt (f : V → ℚ) (S : Finset (Module.Dual F V))
    (hS : S = univ.filter (fun p => W f p ≠ 0)) (hu : ∀ p ∈ S, |W f p| = 1)
    (x : V) (hx : f x ≠ 0) (A : Finset (Module.Dual F V)) (hA : A ⊆ S)
    (hb : ∀ p ∈ A, bad f p x) : 2 * A.card < S.card := by
  have hsub : A ⊆ S.filter (fun p => bad f p x) := fun p hp =>
    mem_filter.mpr ⟨hA hp, hb p hp⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card hsub))
    (strict_majority f S hS hu x hx)

end

/-- With at most four indices, two pairs suffice to cover all the weights.
The two pairs may overlap in the three-index case. -/
theorem five_of_pair_bounds {C : Type*} (T : Finset C) (size : C → ℕ) (m : ℕ)
    (hcover : m ≤ ∑ i ∈ T, size i) (htwo : 2 ≤ T.card)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * (size i + size j) < m) :
    5 ≤ T.card := by
  by_contra hn
  have h : T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
  rcases h with h | h | h
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
    rw [sum_pair hab] at hcover
    have := hpair a (by simp) b (by simp) hab
    omega
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at hcover
    have h₁ := hpair a (by simp) b (by simp) hab
    have h₂ := hpair a (by simp) c (by simp) hac
    omega
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.mp h
    rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
      sum_pair hcd] at hcover
    have h₁ := hpair a (by simp) b (by simp) hab
    have h₂ := hpair c (by simp) d (by simp) hcd
    omega

/-- Every partition is a cover, so disjointness is unnecessary for this bound. -/
theorem five_classes {α : Type*} [DecidableEq α] (S : Finset α) (classes : Finset (Finset α))
    (hcover : S ⊆ classes.biUnion id) (htwo : 2 ≤ classes.card)
    (hpair : ∀ A ∈ classes, ∀ B ∈ classes, A ≠ B → 2 * (A.card + B.card) < S.card) :
    5 ≤ classes.card :=
  five_of_pair_bounds classes Finset.card S.card
    ((card_le_card hcover).trans card_biUnion_le) htwo hpair

theorem five_fibres {α C : Type*} [Fintype C] [DecidableEq C] (S : Finset α) (π : α → C)
    (htwo : 2 ≤ Fintype.card C)
    (hpair : ∀ i j : C, i ≠ j →
      2 * ((S.filter (fun x => π x = i)).card + (S.filter (fun x => π x = j)).card) < S.card) :
    5 ≤ Fintype.card C := by
  rw [← card_univ] at htwo ⊢
  exact five_of_pair_bounds univ (fun i => (S.filter (fun x => π x = i)).card)
    S.card (card_eq_sum_card_fiberwise (f := π) (fun _ _ => mem_univ _)).le
    htwo (fun i _ j _ => hpair i j)

theorem five_quotient_classes {α : Type*} [Fintype α] (r : Setoid α) [Fintype (Quotient r)]
    [DecidableEq (Quotient r)] (htwo : 2 ≤ Fintype.card (Quotient r))
    (hpair : ∀ i j : Quotient r, i ≠ j →
      2 * ((univ.filter (fun x => Quotient.mk r x = i)).card +
        (univ.filter (fun x => Quotient.mk r x = j)).card) < Fintype.card α) :
    5 ≤ Fintype.card (Quotient r) := by
  apply five_fibres univ (Quotient.mk r) htwo
  rwa [card_univ]

end BinaryWalsh
#print axioms BinaryWalsh.defect_sign
#print axioms BinaryWalsh.strict_majority
#print axioms BinaryWalsh.bad_subset_lt
#print axioms BinaryWalsh.five_of_pair_bounds
#print axioms BinaryWalsh.five_classes
#print axioms BinaryWalsh.five_fibres
#print axioms BinaryWalsh.five_quotient_classes
