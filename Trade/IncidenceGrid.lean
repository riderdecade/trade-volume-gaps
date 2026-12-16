import Trade.IncidenceCode
import Trade.IncidenceParity

noncomputable section
namespace Witness.Incidence
open BinaryWalsh
variable {I : Type} [Fintype I] [DecidableEq I]
  (m : Finset I → ℤ) (d : ℕ)

theorem scaled_W (p : Module.Dual F (I → F)) :
    W (scaled m d) p = (parity m (frequency p) : ℚ) / 2^d := by
  rw [W, ← Equiv.sum_comp (code I), parity, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [scaled,Equiv.symm_apply_apply,character,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,div_eq_mul_inv]
  ring

theorem grid_iff : Grid (scaled m d) 1 ↔ dyadic m d := by
  rw [dyadic_iff]
  have nz : (2:ℚ)^d ≠ 0 := pow_ne_zero _ (by decide)
  constructor
  · intro g s
    obtain ⟨z,h⟩ := g (probe s)
    rw [scaled_W,frequency_probe,one_mul,div_eq_iff nz,mul_comm] at h
    exact ⟨z,by exact_mod_cast h⟩
  · intro g p
    obtain ⟨z,h⟩ := g (frequency p)
    refine ⟨z,?_⟩
    rw [scaled_W,one_mul,div_eq_iff nz,mul_comm]
    exact_mod_cast h

theorem dyadic_of_zero (zero : ∀ s : Finset I, s.card < d → upper m s = 0) :
    dyadic m d := by
  intro s
  rcases lt_or_ge s.card d with h|h
  · rw [zero s h,mul_zero]; exact dvd_zero _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) h) _

/-- Convert the normalized rational spectrum to integral variation. -/
theorem integral_value {v j : ℕ} (eq : (v : ℚ) / 2^d = 2 - (1/2 : ℚ)^j) :
    ∃ i ≤ d, v + 2^i = 2^(d+1) := by
  have nz (n : ℕ) : (2 : ℚ)^n ≠ 0 := pow_ne_zero n (by decide)
  have rat : (v : ℚ) * 2^j + 2^d = 2^(d+1) * 2^j := by
    rw [div_pow, one_pow] at eq
    rw [(div_eq_iff (nz d)).mp eq, mul_right_comm, sub_mul, div_mul_cancel₀ _ (nz j),
      pow_succ]
    ring
  have whole : v * 2^j + 2^d = 2^(d+1) * 2^j := by exact_mod_cast rat
  have dvd : 2^j ∣ (2^d : ℕ) := by
    refine ⟨2^(d+1) - v, ?_⟩
    rw [mul_comm, Nat.sub_mul, ← whole, Nat.add_sub_cancel_left]
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (Nat.pow_pos (by decide)) dvd)
  refine ⟨d-j, Nat.sub_le _ _, Nat.eq_of_mul_eq_mul_right
    (Nat.pow_pos (by decide : 0 < 2) (n := j)) ?_⟩
  rwa [Nat.add_mul, ← pow_add, Nat.sub_add_cancel le]

end Witness.Incidence
#print axioms Witness.Incidence.scaled_W
#print axioms Witness.Incidence.grid_iff
#print axioms Witness.Incidence.dyadic_of_zero
#print axioms Witness.Incidence.integral_value
