import Trade.WalshDescent
import Trade.WalshMetric

/-! Positive pair distances, the first gap and the distance levels of a least counterexample. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem pair_mass (f : V → ℚ) (p q : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) :
    mass (mask f (p+q) (W f p * W f q)) = dist f p q := by
  have ha : |W f p * W f q| = 1 := by rw [abs_mul,hp,hq,mul_one]
  unfold dist
  linarith only [mass_mask f (p+q) ha]

theorem zero_or_half (f : V → ℚ) (grid : Grid f 1) (p q : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) :
    dist f p q = 0 ∨ 1/2 ≤ dist f p q := by
  rw [← pair_mass f p q hp hq]
  by_cases z : mask f (p+q) (W f p * W f q) = 0
  · left; simp [z,mass]
  let _ := finiteDual V
  have ha : |W f p * W f q| = 1 := by rw [abs_mul,hp,hq,mul_one]
  exact .inr (grid_floor (by norm_num : (0:ℚ) < 1/2) (cut_grid _ _ ha grid) z)

theorem matching_exists (f : V → ℚ) (x : V) (hx : f x ≠ 0) :
    ∃ q, W f q ≠ 0 ∧ ¬ bad f q x := by
  let _ := finiteDual V
  by_contra! h
  have nn : ∑ q, f x * (W f q * chi q x) ≤ 0 := by
    refine Finset.sum_nonpos fun q _ => ?_
    by_cases eq : W f q = 0
    · simp [eq]
    rw [← mul_assoc]
    exact le_of_lt (h q eq)
  rw [← Finset.mul_sum, inverse, mul_left_comm] at nn
  have hi : (0:ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (not_lt.mpr nn) (mul_pos hi (mul_self_pos.mpr hx))

theorem first_gap (f : V → ℚ) (grid : Grid f 1) (pos : 0 < mass f)
    (low : mass f < 3/2) : mass f = 1 := by
  let _ := finiteDual V
  obtain ⟨p,ne⟩ := spectrum_nonempty f ((mass_pos_iff _).mp pos)
  have hu := unit_spectrum grid (show mass f < 2 by linarith)
  have clear (x : V) : ¬ bad f p x := by
    intro bx
    have hx := bad_ne_zero bx
    obtain ⟨q,nq,good⟩ := matching_exists f x hx
    have hp := hu p ne
    have hq := hu q nq
    have ub := dist_le_mass_sub_one f p q hp hq
    have z := (zero_or_half f grid p q hp hq).resolve_right (by linarith)
    rw [dist_eq f p q hp hq] at z
    have a := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      show (0:ℚ) ≤ if W f p * chi p y ≠ W f q * chi q y then |f y| else 0 by
        split <;> simp [abs_nonneg])).mp z x (Finset.mem_univ _)
    have e : W f p * chi p x = W f q * chi q x := by
      by_contra no
      rw [ite_eq_left no] at a
      exact hx (abs_eq_zero.mp a)
    apply good
    unfold bad at bx ⊢
    rwa [mul_assoc, ← e, ← mul_assoc]
  have w := bad_mass f p (hu p ne)
  simp [clear] at w
  linarith

namespace Obstruction
variable {f : V → ℚ} (h : Obstruction f)
include h

theorem upper (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0) :
    dist f p q < 1 :=
  (dist_le_mass_sub_one f p q (unit_spectrum h.grid h.lt p hp)
    (unit_spectrum h.grid h.lt q hq)).trans_lt (by linarith [h.lt])

theorem levels (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0) (ne : p ≠ q) :
    ∃ j : ℕ, dist f p q = 1 - (1/2 : ℚ)^(j+1) := by
  have hpq : p+q ≠ 0 := fun e => ne (add_right_cancel (e.trans (add_self q).symm))
  have hm := pair_mass f p q (unit_spectrum h.grid h.lt p hp) (unit_spectrum h.grid h.lt q hq)
  rw [← hm]
  apply h.cuts _ hpq
  · rw [abs_mul,unit_spectrum h.grid h.lt p hp,unit_spectrum h.grid h.lt q hq,mul_one]
  · rw [hm]; exact h.upper p q hp hq

theorem bounds (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0) (ne : p ≠ q) :
    1/2 ≤ dist f p q ∧ dist f p q < 1 := by
  refine ⟨?_,h.upper p q hp hq⟩
  obtain ⟨j,e⟩ := h.levels p q hp hq ne
  have z : (1/2:ℚ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [e, pow_succ]
  linarith

theorem discrete (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0) (ne : p ≠ q) :
    dist f p q = 1/2 ∨ dist f p q = 3/4 ∨ 7/8 ≤ dist f p q := by
  obtain ⟨j,e⟩ := h.levels p q hp hq ne
  rcases j with _ | _ | j
  · left; norm_num [e]
  · right; left; norm_num [e]
  right; right
  have z : (1/2:ℚ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [e, pow_succ, pow_succ, pow_succ]
  linarith

theorem overlap (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0) (ne : p ≠ q) :
    ∃ x, bad f p x ∧ bad f q x := by
  apply exists_bad_pair
  apply lt_of_le_of_ne (double_nonneg _ _ _)
  intro eq
  rw [double_eq _ _ _ (unit_spectrum h.grid h.lt p hp) (unit_spectrum h.grid h.lt q hq)] at eq
  obtain ⟨j,e⟩ := h.levels p q hp hq ne
  exact h.fail ⟨j+1, by linarith⟩

end Obstruction
end BinaryWalsh
#print axioms BinaryWalsh.pair_mass
#print axioms BinaryWalsh.zero_or_half
#print axioms BinaryWalsh.matching_exists
#print axioms BinaryWalsh.first_gap
#print axioms BinaryWalsh.Obstruction.upper
#print axioms BinaryWalsh.Obstruction.levels
#print axioms BinaryWalsh.Obstruction.bounds
#print axioms BinaryWalsh.Obstruction.discrete
#print axioms BinaryWalsh.Obstruction.overlap
