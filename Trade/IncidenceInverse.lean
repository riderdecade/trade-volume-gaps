import Trade.IncidenceBase
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Möbius inversion for the upper transform. Alternating the signs of
the input coordinates makes the upper transform an involution. -/
namespace Witness.Incidence

variable {I : Type} [Fintype I] [DecidableEq I]

def coeff (h : Finset I → ℤ) (s : Finset I) : ℤ :=
  ∑ u : Finset I, if s ⊆ u then (-1 : ℤ) ^ (u.card - s.card) * h u else 0

omit [Fintype I] in
theorem alternating_interval (s u : Finset I) :
    (∑ t ∈ u.powerset, if s ⊆ t then (-1 : ℤ) ^ t.card else 0) =
      if u = s then (-1 : ℤ) ^ s.card else 0 := by
  by_cases eq : u = s
  · subst u
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_powerset_self s)]
    · simp
    · intro t ht ne
      exact ite_eq_right fun h => ne ((Finset.mem_powerset.mp ht).antisymm h)
  rw [ite_eq_right eq]
  by_cases sub : s ⊆ u
  · obtain ⟨i, hi, hx⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm eq⟩)
    rw [← Finset.insert_erase hi, Finset.sum_powerset_insert (Finset.notMem_erase i u),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t ht => ?_
    have it : i ∉ t := fun h => Finset.notMem_erase i u (Finset.mem_powerset.mp ht h)
    simp only [Finset.subset_insert_iff_of_notMem hx, Finset.card_insert_of_notMem it,
      pow_succ, Int.mul_neg_one]
    split <;> simp
  · refine Finset.sum_eq_zero fun t ht => ?_
    exact ite_eq_right fun h => sub (h.trans (Finset.mem_powerset.mp ht))

def twist (m : Finset I → ℤ) (s : Finset I) : ℤ := (-1 : ℤ) ^ s.card * m s

omit [Fintype I] [DecidableEq I] in
theorem twist_twice (m : Finset I → ℤ) : twist (twist m) = m := by
  funext s
  simp [twist, ← mul_assoc, ← mul_pow]

theorem signed_inverse (m : Finset I → ℤ) : upper (twist (upper m)) = twist m := by
  funext s
  calc
    upper (twist (upper m)) s = ∑ t : Finset I, ∑ u : Finset I,
        if t ⊆ u then (if s ⊆ t then (-1 : ℤ)^t.card else 0) * m u else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold twist upper
      by_cases h : s ⊆ t <;> simp [h, Finset.mul_sum, mul_ite]
    _ = twist m s := by
      rw [Finset.sum_comm]
      have eq (u : Finset I) :
          Finset.univ.filter (fun t => t ⊆ u) = u.powerset := by ext; simp
      simp_rw [← Finset.sum_filter, eq, ← Finset.sum_mul, alternating_interval]
      simp [twist]

theorem coeff_twist (m : Finset I → ℤ) : coeff m = twist (upper (twist m)) := by
  funext s
  unfold coeff upper twist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : s ⊆ u
  · have hs := Finset.card_le_card h
    rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, ← pow_add,
      show s.card + u.card = s.card + s.card + (u.card - s.card) by omega,
      pow_add, pow_add]
    simp [← mul_pow]
  · simp [h]

theorem upper_coeff (h : Finset I → ℤ) : upper (coeff h) = h := by
  rw [coeff_twist, signed_inverse, twist_twice]

theorem coeff_upper (m : Finset I → ℤ) : coeff (upper m) = m := by
  rw [coeff_twist, signed_inverse, twist_twice]

theorem upper_injective : Function.Injective (upper (I := I)) :=
  Function.LeftInverse.injective coeff_upper

end Witness.Incidence

#print axioms Witness.Incidence.coeff
#print axioms Witness.Incidence.alternating_interval
#print axioms Witness.Incidence.twist
#print axioms Witness.Incidence.twist_twice
#print axioms Witness.Incidence.signed_inverse
#print axioms Witness.Incidence.coeff_twist
#print axioms Witness.Incidence.upper_coeff
#print axioms Witness.Incidence.coeff_upper
#print axioms Witness.Incidence.upper_injective
