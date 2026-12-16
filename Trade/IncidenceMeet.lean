import Trade.IncidenceCost
import Mathlib.Data.Fintype.Prod

/-! Multiplication of upper transforms corresponds to grouping pairs
by their intersection. Variation decreases precisely through cancellation. -/

namespace Witness.Incidence

variable {I : Type} [Fintype I] [DecidableEq I]

def meet (a b : Finset I → ℤ) := coeff (fun s => upper a s * upper b s)

theorem upper_meet (a b : Finset I → ℤ) (s : Finset I) :
    upper (meet a b) s = upper a s * upper b s := by
  rw [meet, upper_coeff]

theorem meet_comm (a b : Finset I → ℤ) : meet a b = meet b a := by
  apply upper_injective
  funext s
  rw [upper_meet, upper_meet, mul_comm]

theorem meet_assoc (a b c : Finset I → ℤ) : meet (meet a b) c = meet a (meet b c) := by
  apply upper_injective
  funext s
  simp only [upper_meet, mul_assoc]

theorem upper_mass (t s : Finset I) :
    upper (unitMass t) s = if s ⊆ t then 1 else 0 := by
  unfold upper
  rw [Finset.sum_eq_single t]
  · simp [unitMass]
  · intro u _ ne
    simp [unitMass, ne]
  · simp

theorem meet_mass (s t : Finset I) :
    meet (unitMass s) (unitMass t) = unitMass (s ∩ t) := by
  apply upper_injective
  funext u
  simp only [upper_meet, upper_mass, Finset.subset_inter_iff]
  by_cases hs : u ⊆ s <;> simp [hs]

theorem meet_unit (a : Finset I → ℤ) : meet a (unitMass Finset.univ) = a := by
  apply upper_injective
  funext s
  simp [upper_meet, upper_mass]

theorem unit_meet (a : Finset I → ℤ) : meet (unitMass Finset.univ) a = a := by
  rw [meet_comm, meet_unit]

theorem meet_evaluates (a b : Finset I → ℤ) :
    meet a b = coeff (evaluates (fun z : Finset I × Finset I => z.1 ∩ z.2)
      (fun z => a z.1 * b z.2)) := by
  unfold meet
  congr 1
  funext s
  unfold evaluates upper
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.subset_inter_iff]
  by_cases hx : s ⊆ x <;> by_cases hy : s ⊆ y <;> simp [hx, hy]

theorem meet_apply (a b : Finset I → ℤ) (s : Finset I) :
    meet a b s = ∑ z : Finset I × Finset I, if z.1 ∩ z.2 = s then a z.1 * b z.2 else 0 := by
  rw [meet_evaluates, coeff_evaluates]

omit [DecidableEq I] in
theorem variation_pairs (a b : Finset I → ℤ) :
    (∑ z : Finset I × Finset I, (a z.1 * b z.2).natAbs) = variation a * variation b := by
  simp only [Fintype.sum_prod_type, Int.natAbs_mul, variation, Finset.sum_mul_sum]

theorem variation_meet_le (a b : Finset I → ℤ) :
    variation (meet a b) ≤ variation a * variation b := by
  rw [meet_evaluates, ← variation_pairs]
  exact cost_le _ _

theorem variation_meet_eq_iff (a b : Finset I → ℤ) :
    variation (meet a b) = variation a * variation b ↔
      ∀ s : Finset I, (∀ x y : Finset I, x ∩ y = s → 0 ≤ a x * b y) ∨
        (∀ x y : Finset I, x ∩ y = s → a x * b y ≤ 0) := by
  rw [meet_evaluates, ← variation_pairs, cost_eq_iff]
  simp only [Prod.forall]

end Witness.Incidence

#print axioms Witness.Incidence.meet
#print axioms Witness.Incidence.upper_meet
#print axioms Witness.Incidence.meet_comm
#print axioms Witness.Incidence.meet_assoc
#print axioms Witness.Incidence.upper_mass
#print axioms Witness.Incidence.meet_mass
#print axioms Witness.Incidence.meet_unit
#print axioms Witness.Incidence.unit_meet
#print axioms Witness.Incidence.meet_evaluates
#print axioms Witness.Incidence.meet_apply
#print axioms Witness.Incidence.variation_pairs
#print axioms Witness.Incidence.variation_meet_le
#print axioms Witness.Incidence.variation_meet_eq_iff
