import Trade.WalshClassification
import Trade.TradeExistence

/-! Volume gaps for trades with arbitrary multiplicities.
The realizations may use a larger set of labels. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

section
variable {I : Type} [Fintype I] (a b : (I → Bool) → ℕ) (t k : ℕ)

def volume := ∑ x, a x

theorem trade_gap (h : IsTrade a b t)
    (pos : 0 < volume a) (hi : volume a < 2^(t+1)) :
    ∃ i ≤ t, volume a + 2^i = 2^(t+1) :=
  trade_gap_of_grid_gap a b t h pos hi grid_gap

theorem fixed_block_gap (h : IsFixedTrade a b t k)
    (pos : 0 < volume a) (hi : volume a < 2^(t+1)) :
    ∃ i ≤ t, volume a + 2^i = 2^(t+1) :=
  trade_gap a b t (fixed_to_trade a b t k h) pos hi

theorem paper_trade_gap (h : IsTrade a b t)
    (lo : 2^t < volume a) (hi : volume a < 2^(t+1)) :
    ∃ i < t, volume a + 2^i = 2^(t+1) := by
  obtain ⟨i,le,e⟩ := trade_gap a b t h ((Nat.pow_pos (by decide : 0 < 2)).trans lo) hi
  refine ⟨i,lt_of_le_of_ne le ?_,e⟩
  rintro rfl
  rw [pow_succ] at e
  omega

/-- Fixed block size, exactly t labels tested. No simplicity or bound on
individual multiplicities. The sums use the caller's decidable equality. -/
theorem paper_fixed_gap [D : DecidableEq I] (tk : t < k)
    (left : ∀ x, a x ≠ 0 → (labels x).card = k)
    (right : ∀ x, b x ≠ 0 → (labels x).card = k)
    (disjoint : ∀ x, a x = 0 ∨ b x = 0)
    (top : ∀ E : Finset I, E.card = t → containsCount a E = containsCount b E)
    (lo : 2^t < ∑ x, a x) (hi : ∑ x, a x < 2^(t+1)) :
    ∃ i < t, (∑ x, a x) + 2^i = 2^(t+1) := by
  have hD : D = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst D
  exact paper_trade_gap a b t (fixed_to_trade a b t k
    ⟨tk.le,left,right,disjoint,top⟩) lo hi

end

theorem trade_spectrum (t m : ℕ) (pos : 0 < m) (hi : m < 2^(t+1)) :
    (∃ (I : Type) (_ : Fintype I) (a b : (I → Bool) → ℕ), IsTrade a b t ∧ volume a = m) ↔
    ∃ i ≤ t, m + 2^i = 2^(t+1) := by
  constructor
  · rintro ⟨I,fin,a,b,h,rfl⟩
    exact trade_gap a b t h pos hi
  · rintro ⟨i,le,e⟩
    obtain ⟨I,fin,a,b,h,v⟩ := trade_exists t i le
    exact ⟨I,fin,a,b,h,Nat.add_right_cancel (v.trans e.symm)⟩

theorem fixed_trade_spectrum (t k m : ℕ) (hk : t < k) (pos : 0 < m) (hi : m < 2^(t+1)) :
    (∃ (I : Type) (_ : Fintype I) (a b : (I → Bool) → ℕ),
      IsFixedTrade a b t k ∧ volume a = m) ↔
    ∃ i ≤ t, m + 2^i = 2^(t+1) := by
  constructor
  · rintro ⟨I,fin,a,b,h,rfl⟩
    exact fixed_block_gap a b t k h pos hi
  · rintro ⟨i,le,e⟩
    obtain ⟨I,fin,a,b,h,v⟩ := fixed_trade_exists t i k le hk
    exact ⟨I,fin,a,b,h,Nat.add_right_cancel (v.trans e.symm)⟩

end BinaryWalsh
#print axioms BinaryWalsh.volume
#print axioms BinaryWalsh.trade_gap
#print axioms BinaryWalsh.fixed_block_gap
#print axioms BinaryWalsh.paper_trade_gap
#print axioms BinaryWalsh.paper_fixed_gap
#print axioms BinaryWalsh.trade_spectrum
#print axioms BinaryWalsh.fixed_trade_spectrum
