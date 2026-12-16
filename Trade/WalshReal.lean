import Trade.WalshBasic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators

/-! Integer spectra of real-valued functions and normalized Fourier norms. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

def realW (f : V → ℝ) (p : Module.Dual F V) : ℝ := ∑ x, f x * (chi p x : ℝ)

theorem real_inverse [Fintype (Module.Dual F V)] (f : V → ℝ) (x : V) :
    (∑ p, realW f p * chi p x) = (Fintype.card V : ℝ) * f x := by
  have hd (y : V) : (∑ p : Module.Dual F V, (chi p y : ℝ) * chi p x) =
      if y = x then (Fintype.card V : ℝ) else 0 := by
    by_cases e : y = x <;> simpa [e] using congrArg (fun z : ℚ => (z : ℝ)) (dual_orthogonality y x)
  simp only [realW, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hd, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq', mul_comm]

/-- An integer spectrum recovers a rational function, including in dimension zero. -/
theorem rational_of_integer_spectrum (f : V → ℝ) (g : ∀ p, ∃ z : ℤ, realW f p = z) :
    ∃ u : V → ℚ, (∀ x, (u x : ℝ) = f x) ∧ Grid u 1 := by
  let _ : Fintype (Module.Dual F V) :=
    Fintype.ofInjective (fun p : Module.Dual F V => (p : V → F))
      (fun _ _ e => LinearMap.ext fun x => congrFun e x)
  choose z hz using g
  let u := fun x => (∑ p, (z p : ℚ) * chi p x) / (Fintype.card V : ℚ)
  have hu (x : V) : (u x : ℝ) = f x := by
    unfold u
    push_cast
    apply (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
    simp only [← hz, real_inverse, mul_comm (f x)]
  refine ⟨u, hu, fun p => ⟨z p, ?_⟩⟩
  apply Rat.cast_injective (α := ℝ)
  simpa [W, hu, realW] using hz p

theorem cast_gap_value (j : ℕ) :
    ((2 - (1 / 2 : ℚ) ^ j : ℚ) : ℝ) = 2 - (1 / 2 : ℝ) ^ j := by
  have hp : (((1 / 2 : ℚ) ^ j : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) ^ j :=
    map_pow (Rat.castHom ℝ) (1 / 2 : ℚ) j
  rw [Rat.cast_sub, hp]
  norm_num

theorem real_grid_gap_of_gap
    (gap : ∀ f : V → ℚ, Grid f 1 → 0 < mass f → mass f < 2 →
      ∃ j : ℕ, mass f = 2 - (1 / 2 : ℚ) ^ j)
    (f : V → ℝ) (g : ∀ p, ∃ z : ℤ, realW f p = z) (hne : f ≠ 0)
    (hlt : (∑ x, |f x|) < 2) : ∃ j : ℕ, (∑ x, |f x|) = 2 - (1 / 2 : ℝ) ^ j := by
  obtain ⟨u, hu, gu⟩ := rational_of_integer_spectrum f g
  have hm : (mass u : ℝ) = ∑ x, |f x| := by simp [mass, hu]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hx' : u x ≠ 0 := fun e => hx (by rw [← hu, e]; simp)
  have pos : 0 < mass u := Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨x, Finset.mem_univ x, abs_pos.mpr hx'⟩
  rw [← hm] at hlt ⊢
  obtain ⟨j, hj⟩ := gap u gu pos (by exact_mod_cast hlt)
  exact ⟨j, by rw [hj, cast_gap_value]⟩

/-- The normalized spectrum of an integer-valued function on the original space. -/
def integerHat (g : V → ℤ) (p : Module.Dual F V) : ℚ :=
  W (fun x => (g x : ℚ)) p / (Fintype.card V : ℚ)

variable [Fintype (Module.Dual F V)]

def fourierNorm (g : V → ℤ) : ℚ := mass (integerHat g)

theorem W_integerHat (g : V → ℤ) (x : V) :
    W (integerHat g) (Module.evalEquiv F V x) = (g x : ℚ) := by
  have hc : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  calc
    _ = ∑ p, W (fun y => (g y : ℚ)) p * chi p x := by
      rw [W, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have he : chi (Module.evalEquiv F V x) p = chi p x := rfl
      rw [integerHat, he, ← mul_assoc, mul_div_cancel₀ _ hc]
    _ = _ := inverse (fun y => (g y : ℚ)) x

theorem integerHat_grid (g : V → ℤ) : Grid (integerHat g) 1 := by
  intro q
  obtain ⟨x, rfl⟩ := (Module.evalEquiv F V).surjective q
  exact ⟨g x, by rw [W_integerHat, one_mul]⟩

theorem integer_fourier_norm_gap_of_gap
    (gap : ∀ f : Module.Dual F V → ℚ, Grid f 1 → 0 < mass f → mass f < 2 →
      ∃ j : ℕ, mass f = 2 - (1 / 2 : ℚ) ^ j)
    (g : V → ℤ) (hne : g ≠ 0) (hlt : fourierNorm g < 2) :
    ∃ j : ℕ, fourierNorm g = 2 - (1 / 2 : ℚ) ^ j := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have h := abs_W_le_mass (integerHat g) (Module.evalEquiv F V x)
  rw [W_integerHat] at h
  have hp : 0 < |(g x : ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
  exact gap (integerHat g) (integerHat_grid g) (hp.trans_le h) hlt

def realFourierNorm (g : V → ℤ) : ℝ :=
  ∑ p, |realW (fun x => (g x : ℝ)) p / (Fintype.card V : ℝ)|

theorem cast_fourierNorm (g : V → ℤ) : (fourierNorm g : ℝ) = realFourierNorm g := by
  simp [fourierNorm, mass, integerHat, W, realFourierNorm, realW]

theorem real_integer_fourier_norm_gap_of_gap
    (gap : ∀ f : Module.Dual F V → ℚ, Grid f 1 → 0 < mass f → mass f < 2 →
      ∃ j : ℕ, mass f = 2 - (1 / 2 : ℚ) ^ j)
    (g : V → ℤ) (hne : g ≠ 0) (hlt : realFourierNorm g < 2) :
    ∃ j : ℕ, realFourierNorm g = 2 - (1 / 2 : ℝ) ^ j := by
  rw [← cast_fourierNorm] at hlt ⊢
  obtain ⟨j, hj⟩ := integer_fourier_norm_gap_of_gap gap g hne (by exact_mod_cast hlt)
  exact ⟨j, by rw [hj, cast_gap_value]⟩

end BinaryWalsh
#print axioms BinaryWalsh.realW
#print axioms BinaryWalsh.real_inverse
#print axioms BinaryWalsh.rational_of_integer_spectrum
#print axioms BinaryWalsh.cast_gap_value
#print axioms BinaryWalsh.real_grid_gap_of_gap
#print axioms BinaryWalsh.integerHat
#print axioms BinaryWalsh.fourierNorm
#print axioms BinaryWalsh.W_integerHat
#print axioms BinaryWalsh.integerHat_grid
#print axioms BinaryWalsh.integer_fourier_norm_gap_of_gap
#print axioms BinaryWalsh.realFourierNorm
#print axioms BinaryWalsh.cast_fourierNorm
#print axioms BinaryWalsh.real_integer_fourier_norm_gap_of_gap
