import Trade.TradeTransfer

/-! For a fixed block size, equality at level t descends one level at a time
by counting pairs of a block copy and one additional label. -/

noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {I : Type} [Fintype I] (a b : (I → Bool) → ℕ) (t k : ℕ)

def FixedBlocks : Prop := ∀ x, a x ≠ 0 → (labels x).card = k

/-- Both sides consist of k-element blocks, and counts are compared only
at sets of exactly t labels. -/
def IsFixedTrade : Prop :=
  t ≤ k ∧ FixedBlocks a k ∧ FixedBlocks b k ∧ (∀ x, a x = 0 ∨ b x = 0) ∧
  ∀ E : Finset I, E.card = t → containsCount a E = containsCount b E

/-- Each copy containing E contributes once for each of its k - |E| extra labels. -/
theorem count_extensions (fixed : FixedBlocks a k) (E : Finset I) :
    (∑ i ∈ Finset.univ \ E, containsCount a (insert i E)) =
      (k - E.card) * containsCount a E := by
  simp only [containsCount, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : E ⊆ labels x
  · by_cases ha : a x = 0
    · simp [ha]
    have extra : ((Finset.univ \ E).filter fun i => insert i E ⊆ labels x) = labels x \ E := by
      ext i
      simp [Finset.insert_subset_iff, hx, and_comm]
    rw [← Finset.sum_filter, extra, Finset.sum_const, Finset.card_sdiff_of_subset hx,
      fixed x ha, smul_eq_mul, ite_eq_left hx]
  · simp [Finset.insert_subset_iff, hx]

theorem fixed_to_trade (h : IsFixedTrade a b t k) : IsTrade a b t := by
  obtain ⟨tk, fa, fb, disj, top⟩ := h
  refine ⟨disj, ?_⟩
  have descend (n : ℕ) (E : Finset I) (size : E.card + n = t) :
      containsCount a E = containsCount b E := by
    induction n generalizing E with
    | zero => exact top E size
    | succ n ih =>
      have positive : 0 < k - E.card := by omega
      apply Nat.eq_of_mul_eq_mul_left positive
      rw [← count_extensions a k fa, ← count_extensions b k fb]
      refine Finset.sum_congr rfl fun i hi => ih (insert i E) ?_
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2]
      omega
  exact fun E hE => descend (t - E.card) E (Nat.add_sub_of_le hE)

theorem fixed_gap_of_grid_gap (h : IsFixedTrade a b t k)
    (pos : 0 < ∑ x, a x) (small : ∑ x, a x < 2^(t+1))
    (gap : ∀ f : (I → F) → ℚ, Grid f 1 → 0 < mass f → mass f < 2 →
      ∃ j : ℕ, mass f = 2 - (1/2 : ℚ)^j) :
    ∃ i ≤ t, (∑ x, a x) + 2^i = 2^(t+1) :=
  trade_gap_of_grid_gap a b t (fixed_to_trade a b t k h) pos small gap

end BinaryWalsh

#print axioms BinaryWalsh.FixedBlocks
#print axioms BinaryWalsh.IsFixedTrade
#print axioms BinaryWalsh.count_extensions
#print axioms BinaryWalsh.fixed_to_trade
#print axioms BinaryWalsh.fixed_gap_of_grid_gap
