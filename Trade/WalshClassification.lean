import Trade.WalshCentre
import Trade.WalshNoCentre
import Trade.WalshSmall
import Trade.WalshReal

/-! Classification on arbitrary finite binary vector spaces. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

open Slice in
theorem no_obstruction (f : V → ℚ) (h : Obstruction f) : False := by
  let _ := finiteDual V
  have one (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0)
      (ne : p ≠ q) : dist f p q = 1/2 := by
    have sp : p ∈ S f := mem_S.mpr hp
    have sq : q ∈ S f := mem_S.mpr hq
    have eq : block f p = block f q := by
      by_contra e
      exact multiple_impossible h (five h sp sq e)
    have m : q ∈ block f p := eq.symm ▸ block_self sq
    exact (mem_block.mp m).2.resolve_left ne
  exact no_centre_case f h one (fun x hx ha => centre_case f h one x hx ha)

/-- The grid gap in all finite dimensions. -/
theorem grid_gap (f : V → ℚ) (g : Grid f 1) (pos : 0 < mass f) (lt : mass f < 2) :
    ∃ j : ℕ, mass f = 2 - (1/2 : ℚ)^j :=
  grid_gap_of_no_obstruction (fun _ _ _ _ => no_obstruction) f g pos lt

theorem real_grid_gap (f : V → ℝ) (g : ∀ p, ∃ z : ℤ, realW f p = z)
    (hne : f ≠ 0) (hlt : (∑ x, |f x|) < 2) :
    ∃ j : ℕ, (∑ x, |f x|) = 2 - (1/2 : ℝ)^j :=
  real_grid_gap_of_gap grid_gap f g hne hlt

variable [Fintype (Module.Dual F V)]
theorem integer_fourier_norm_gap (g : V → ℤ) (hne : g ≠ 0) (hlt : fourierNorm g < 2) :
    ∃ j : ℕ, fourierNorm g = 2 - (1/2 : ℚ)^j :=
  integer_fourier_norm_gap_of_gap grid_gap g hne hlt

theorem real_integer_fourier_norm_gap (g : V → ℤ) (hne : g ≠ 0)
    (hlt : realFourierNorm g < 2) :
    ∃ j : ℕ, realFourierNorm g = 2 - (1/2 : ℝ)^j :=
  real_integer_fourier_norm_gap_of_gap grid_gap g hne hlt

end BinaryWalsh
#print axioms BinaryWalsh.no_obstruction
#print axioms BinaryWalsh.grid_gap
#print axioms BinaryWalsh.real_grid_gap
#print axioms BinaryWalsh.integer_fourier_norm_gap
#print axioms BinaryWalsh.real_integer_fourier_norm_gap
