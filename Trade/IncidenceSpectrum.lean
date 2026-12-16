import Trade.IncidenceGrid
import Trade.WalshClassification

/-! The small-variation spectrum in the integer incidence algebra.
Only the binary Fourier classification is used in this deduction. -/
noncomputable section
namespace Witness.Incidence
open BinaryWalsh
variable {I : Type} [Fintype I] [DecidableEq I]
  (m : Finset I → ℤ) (d : ℕ)

theorem raw_gap (g : dyadic m d) (pos : 0 < variation m)
    (lt : variation m < 2^(d+1)) :
    ∃ i ≤ d, variation m + 2^i = 2^(d+1) := by
  have hp : 0 < (2 : ℚ)^d := pow_pos (by decide) _
  have lo : 0 < mass (scaled m d) := by
    rw [scaled_mass]; exact div_pos (Nat.cast_pos.mpr pos) hp
  have hi : mass (scaled m d) < 2 := by
    rw [scaled_mass,div_lt_iff₀ hp, ← pow_succ']
    exact_mod_cast lt
  obtain ⟨j,h⟩ := grid_gap _ ((grid_iff _ _).mpr g) lo hi
  rw [scaled_mass] at h
  exact integral_value d h

theorem floor (g : dyadic m d) (pos : 0 < variation m) : 2^d ≤ variation m := by
  rcases lt_or_ge (variation m) (2^(d+1)) with h|h
  · obtain ⟨i,le,eq⟩ := raw_gap m d g pos h
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [pow_succ] at eq
    omega
  · rw [pow_succ] at h
    omega

theorem even_of_dyadic (hd : 0 < d) (g : dyadic m d) : 2 ∣ variation m := by
  have e : (2:ℤ) ∣ ∑ u, m u := by
    have h := dvd_trans (pow_dvd_pow (2:ℤ) (show 1 ≤ d from hd)) (g ∅)
    simpa [upper] using h
  have diff : (2:ℤ) ∣ (variation m : ℤ) - ∑ u, m u := by
    rw [variation,Nat.cast_sum,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro u _
    omega
  have all : (2:ℤ) ∣ (variation m : ℤ) := by simpa using dvd_add diff e
  exact_mod_cast all

theorem gap (hd : 0 < d) (g : dyadic m d) (pos : 0 < variation m)
    (lt : variation m < 2^(d+1)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ variation m + 2^i = 2^(d+1) := by
  obtain ⟨i,le,h⟩ := raw_gap m d g pos lt
  refine ⟨i,?_,le,h⟩
  have even := even_of_dyadic m d hd g
  by_contra! bad
  rw [show i = 0 by omega,pow_zero,pow_succ] at h
  omega

theorem minimum_form (g : dyadic m d) (eq : variation m = 2^d) :
    ∃ (L : Submodule F (I → F)) (a : ℕ),
    ∀ u : Finset I, m u ≠ 0 →
      (∀ t : Finset I, m t ≠ 0 ↔ code I u + code I t ∈ L) ∧
      (m u).natAbs * 2^a = 2^d := by
  let _ := finiteDual (I → F)
  have mass_one : mass (scaled m d) = 1 := by
    rw [scaled_mass,eq,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
  have grid := (grid_iff m d).mpr g
  obtain ⟨p,hp⟩ := exists_frequency _ (show mass (scaled m d) ≠ 0 by rw [mass_one]; decide)
  obtain ⟨a,amp⟩ := minimal_integral _ (by decide) mass_one grid
  have nz (u : Finset I) : scaled m d (code I u) ≠ 0 ↔ m u ≠ 0 := by
    simp [scaled]
  refine ⟨alignmentSpace (scaled m d) p, a, fun u hu => ⟨?_,?_⟩⟩
  · intro t
    have e := support_coset _ (by decide) mass_one grid hp ((nz u).mpr hu)
      (code I u + code I t)
    rw [← add_assoc, BinaryWalsh.add_self,zero_add,nz] at e
    exact e
  · have h := amp _ ((nz u).mpr hu)
    have cast (n : ℤ) : (n.natAbs : ℚ) = |(n : ℚ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [scaled,Equiv.symm_apply_apply,div_eq_mul_inv,abs_mul,← cast,
      abs_of_pos (inv_pos.mpr (pow_pos (by decide : (0:ℚ) < 2) d)),← div_eq_mul_inv,
      div_eq_div_iff (by positivity) (by positivity),one_mul] at h
    exact_mod_cast h

end Witness.Incidence

#print axioms Witness.Incidence.raw_gap
#print axioms Witness.Incidence.floor
#print axioms Witness.Incidence.even_of_dyadic
#print axioms Witness.Incidence.gap
#print axioms Witness.Incidence.minimum_form
