import Trade.IncidenceExtremes
import Mathlib.Order.Interval.Finset.Fin

/-! Two intervals of length d overlapping in i-1 positions realize the
prescribed mass. The entire upper transform is supported at level d. -/
namespace Witness.Incidence

theorem attain_value (d i : ℕ) (lo : 1 ≤ i) (hi : i ≤ d) :
    ∃ m : Finset (Fin (2*d+1)) → ℤ,
      (∀ s : Finset (Fin (2*d+1)), s.card < d → upper m s = 0) ∧
      variation m + 2^i = 2^(d+1) := by
  let l : Fin (2*d+1) := ⟨d+1-i,by omega⟩
  let a : Fin (2*d+1) := ⟨d,by omega⟩
  let r : Fin (2*d+1) := ⟨2*d+1-i,by omega⟩
  let s := Finset.Ico 0 a
  let t := Finset.Ico l r
  have hs : s.card = d := by simp [s,Fin.card_Ico,a]
  have ht : t.card = d := by
    rw [show t = Finset.Ico l r from rfl,Fin.card_Ico]
    dsimp [l,r]
    omega
  have overlap : (s ∩ t).card + 1 = i := by
    have z : 0 ≤ l := Fin.zero_le _
    have ar : a ≤ r := by change d ≤ 2*d+1-i; omega
    unfold s t
    rw [Finset.Ico_inter_Ico,max_eq_right z,min_eq_left ar,Fin.card_Ico]
    dsimp [a,l]
    omega
  refine ⟨coeff (fun u => spike s 1 u - spike t 1 u),?_,?_⟩
  · intro u hu
    have us : u ≠ s := fun e => by subst u; omega
    have ut : u ≠ t := fun e => by subst u; omega
    rw [upper_coeff]
    simp [spike,us,ut]
  · have total := spike_diff_cost s t (hs.trans ht.symm)
    rw [← pow_succ',← pow_succ',overlap,hs] at total
    exact total

end Witness.Incidence

#print axioms Witness.Incidence.attain_value
