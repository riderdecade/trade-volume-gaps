import Trade.IncidenceInverse
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Witness.Incidence

variable {I : Type} [Fintype I] [DecidableEq I]
variable {Y : Type} [Fintype Y]

def evaluates (A : Y → Finset I) (w : Y → ℤ) (s : Finset I) : ℤ :=
  ∑ y, if s ⊆ A y then w y else 0

theorem coeff_evaluates (A : Y → Finset I) (w : Y → ℤ) (u : Finset I) :
    coeff (evaluates A w) u = ∑ y, if A y = u then w y else 0 := by
  have eq : evaluates A w = upper (fun v => ∑ y, if A y = v then w y else 0) := by
    funext s
    unfold evaluates upper
    simp_rw [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (A y)]
    · simp
    · intro v _ ne
      simp [Ne.symm ne]
    · simp
  rw [eq, coeff_upper]

theorem attained (h : Finset I → ℤ) : evaluates id (coeff h) = h :=
  upper_coeff h

omit [Fintype Y] in
theorem abs_sum_eq_iff (s : Finset Y) (w : Y → ℤ) :
    (∑ y ∈ s, w y).natAbs = ∑ y ∈ s, (w y).natAbs ↔
      (∀ y ∈ s, 0 ≤ w y) ∨ (∀ y ∈ s, w y ≤ 0) := by
  have pos (y : Y) (_ : y ∈ s) : w y ≤ ((w y).natAbs : ℤ) := Int.le_natAbs
  have neg (y : Y) (_ : y ∈ s) : -w y ≤ ((w y).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -w y))
  rw [Int.natAbs_eq_iff, Nat.cast_sum, ← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib,
    Finset.sum_eq_sum_iff_of_le pos, Finset.sum_eq_sum_iff_of_le neg]
  exact or_congr (forall_congr' fun y => forall_congr' fun _ => by omega)
    (forall_congr' fun y => forall_congr' fun _ => by omega)

theorem sum_fibres (A : Y → Finset I) (w : Y → ℤ) :
    (∑ u : Finset I, ∑ y with A y = u, (w y).natAbs) = ∑ y, (w y).natAbs := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem fibre_le (A : Y → Finset I) (w : Y → ℤ) (u : Finset I) :
    (coeff (evaluates A w) u).natAbs ≤ ∑ y with A y = u, (w y).natAbs := by
  rw [coeff_evaluates, ← Finset.sum_filter]
  exact Int.natAbs_sum_le _ _

theorem cost_le (A : Y → Finset I) (w : Y → ℤ) :
    variation (coeff (evaluates A w)) ≤ ∑ y, (w y).natAbs :=
  (Finset.sum_le_sum (fun u _ => fibre_le A w u)).trans_eq (sum_fibres A w)

/-- Attainment permits zeros, and signs may vary between distinct fibres. -/
theorem cost_eq_iff (A : Y → Finset I) (w : Y → ℤ) :
    variation (coeff (evaluates A w)) = ∑ y, (w y).natAbs ↔
      ∀ u, (∀ y, A y = u → 0 ≤ w y) ∨ (∀ y, A y = u → w y ≤ 0) := by
  rw [← sum_fibres A w, variation, Finset.sum_eq_sum_iff_of_le (fun u _ => fibre_le A w u)]
  simp only [Finset.mem_univ, forall_const, coeff_evaluates, ← Finset.sum_filter,
    abs_sum_eq_iff, Finset.mem_filter, true_and]

end Witness.Incidence

#print axioms Witness.Incidence.evaluates
#print axioms Witness.Incidence.coeff_evaluates
#print axioms Witness.Incidence.attained
#print axioms Witness.Incidence.abs_sum_eq_iff
#print axioms Witness.Incidence.sum_fibres
#print axioms Witness.Incidence.fibre_le
#print axioms Witness.Incidence.cost_le
#print axioms Witness.Incidence.cost_eq_iff
