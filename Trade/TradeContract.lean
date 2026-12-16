import Trade.TradeGap

/-! A standalone statement of the repeated-block gaps conjecture.
The public signature uses only finite sets, functions and natural numbers. -/
namespace TradeContract

/-- Every block B carries its own multiplicity. Only the containment equations
for sets of exactly t points are supplied. v and k are fixed throughout. -/
theorem gaps {v k t : ℕ} (tk : t < k)
    (a b : Finset (Fin v) → ℕ)
    (fixed : ∀ B, a B ≠ 0 ∨ b B ≠ 0 → B.card = k)
    (disjoint : ∀ B, a B = 0 ∨ b B = 0)
    (balanced : ∀ E : Finset (Fin v), E.card = t →
      (∑ B : Finset (Fin v), if E ⊆ B then a B else 0) =
      (∑ B : Finset (Fin v), if E ⊆ B then b B else 0))
    (lo : 2^t < ∑ B, a B) (hi : ∑ B, a B < 2^(t+1)) :
    ∃ i < t, (∑ B, a B) = 2^(t+1) - 2^i := by
  classical
  let e : (Fin v → Bool) ≃ Finset (Fin v) :=
    { toFun := BinaryWalsh.labels
      invFun := fun B i => decide (i ∈ B)
      left_inv := by
        intro x
        funext i
        simp [BinaryWalsh.labels]
      right_inv := by
        intro B
        ext i
        simp [BinaryWalsh.labels] }
  have count (w : Finset (Fin v) → ℕ) (E : Finset (Fin v)) :
      BinaryWalsh.containsCount (fun x => w (e x)) E =
      ∑ B : Finset (Fin v), if E ⊆ B then w B else 0 := by
    unfold BinaryWalsh.containsCount
    rw [Finset.sum_filter]
    have he := Equiv.sum_comp e (fun B => if E ⊆ B then w B else 0)
    convert he using 1
    congr 1
    exact congrArg (@Finset.univ (Fin v → Bool)) (Subsingleton.elim _ _)
    funext x
    dsimp only [e,Equiv.coe_fn_mk]
    split <;> rfl
  have total : (∑ x, a (e x)) = ∑ B, a B := Equiv.sum_comp e a
  obtain ⟨i,lt,eq⟩ := BinaryWalsh.paper_fixed_gap (fun x => a (e x)) (fun x => b (e x)) t k tk
    (fun x h => fixed (e x) (.inl h)) (fun x h => fixed (e x) (.inr h))
    (fun x => disjoint (e x)) (fun E size => by rw [count, count, balanced E size])
    (total.symm ▸ lo) (total.symm ▸ hi)
  exact ⟨i,lt,by omega⟩
end TradeContract
#print axioms TradeContract.gaps
