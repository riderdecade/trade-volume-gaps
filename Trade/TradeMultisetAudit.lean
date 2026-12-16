import Trade.TradeContract
import Trade.ChartTrade

/-! Literal multiset formulation of the volume gaps for (v,k,t) trades.
Each occurrence of a block contributes separately, including in every test. -/
namespace TradeMultisetAudit
abbrev Side (v : ℕ) := Multiset (Finset (Fin v))
variable {v : ℕ}

def copies (A : Side v) (E : Finset (Fin v)) : ℕ :=
  (A.filter (fun B => E ⊆ B)).card

theorem copies_eq (A : Side v) (E : Finset (Fin v)) :
    copies A E = ∑ B : Finset (Fin v), if E ⊆ B then A.count B else 0 := by
  unfold copies
  rw [← Multiset.sum_count_eq_card (s := Finset.univ)
    (m := A.filter (fun B => E ⊆ B)) (fun _ _ => Finset.mem_univ _)]
  simp_rw [Multiset.count_filter]

def Gaps : Prop :=
  ∀ {v k t : ℕ}, t < k → ∀ a b : Finset (Fin v) → ℕ,
    (∀ B, a B ≠ 0 ∨ b B ≠ 0 → B.card = k) →
    (∀ B, a B = 0 ∨ b B = 0) →
    (∀ E : Finset (Fin v), E.card = t →
      (∑ B : Finset (Fin v), if E ⊆ B then a B else 0) =
      (∑ B : Finset (Fin v), if E ⊆ B then b B else 0)) →
    2^t < (∑ B, a B) → (∑ B, a B) < 2^(t+1) →
    ∃ i < t, (∑ B, a B) = 2^(t+1) - 2^i

def IsTrade (k t : ℕ) (A B : Side v) : Prop :=
  (∀ b, b ∈ A ∨ b ∈ B → b.card = k) ∧
  (∀ b, b ∈ A → b ∉ B) ∧
  (∀ E : Finset (Fin v), E.card = t → copies A E = copies B E)

def Spectrum : Prop :=
  ∀ {v k t : ℕ}, t < k → ∀ A B : Side v, IsTrade k t A B →
    2^t < A.card → A.card < 2^(t+1) → ∃ j < t, A.card + 2^j = 2^(t+1)

theorem toMultiset (g : Gaps) : Spectrum := by
  intro v k t tk A B T lo hi
  obtain ⟨fixed,disj,bal⟩ := T
  have total : (∑ b, A.count b) = A.card :=
    Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
  have h := g tk (fun b => A.count b) (fun b => B.count b)
    (fun b hb => fixed b (hb.imp
      (fun h => Multiset.count_pos.mp (Nat.pos_of_ne_zero h))
      (fun h => Multiset.count_pos.mp (Nat.pos_of_ne_zero h))))
    (fun b => by
      by_cases ha : b ∈ A
      · exact .inr (Multiset.count_eq_zero.mpr (disj b ha))
      · exact .inl (Multiset.count_eq_zero.mpr ha))
    (fun E he => by rw [← copies_eq, ← copies_eq, bal E he])
    (by rw [total]; exact lo) (by rw [total]; exact hi)
  obtain ⟨j,jt,eq⟩ := h
  rw [total] at eq
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ t+1 by omega)
  exact ⟨j,jt,by omega⟩

/-- The conjecture as restated by Asgari and Soltankhah, p. 2. -/
def Intervals : Prop :=
  ∀ {v k t : ℕ}, t < k → ∀ A B : Side v, IsTrade k t A B →
    ∀ i < t, ¬ (2^(t+1) - 2^(t-i) < A.card ∧ A.card < 2^(t+1) - 2^(t-i-1))

theorem excluded (s : Spectrum) : Intervals := by
  intro v k t tk A B h i it inGap
  have mono := fun {a b : ℕ} (le : a ≤ b) => Nat.pow_le_pow_right (by decide : 0 < 2) le
  have top := mono (show t-i ≤ t by omega)
  have twice : 2^(t+1) = 2^t * 2 := pow_succ _ _
  have lower : 2^t ≤ 2^(t+1) - 2^(t-i) := by omega
  obtain ⟨j,_,eq⟩ := s tk A B h (lt_of_le_of_lt lower inGap.1)
    (lt_of_lt_of_le inGap.2 (Nat.sub_le _ _))
  by_cases left : t-i ≤ j
  · have := mono left
    omega
  · have := mono (show j ≤ t-i-1 by omega)
    omega

theorem viaContract : Intervals := excluded (toMultiset (@TradeContract.gaps))
theorem viaChart : Intervals := excluded (toMultiset (@ChartTrade.gaps))

end TradeMultisetAudit
#print axioms TradeMultisetAudit.copies_eq
#print axioms TradeMultisetAudit.toMultiset
#print axioms TradeMultisetAudit.excluded
#print axioms TradeMultisetAudit.viaContract
#print axioms TradeMultisetAudit.viaChart
