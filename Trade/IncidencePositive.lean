import Trade.IncidenceBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Positive and negative multiplicities of an integral incidence vector.
For balanced input the two disjoint parts each carry half the variation. -/

namespace Witness.Incidence

variable {I : Type} [Fintype I]

def diff (a b : Finset I → ℕ) (u : Finset I) : ℤ := (a u : ℤ) - (b u : ℤ)

theorem variation_le (a b : Finset I → ℕ) :
    variation (diff a b) ≤ (∑ u, a u) + ∑ u, b u := by
  rw [variation, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  unfold diff
  omega

theorem variation_eq_iff (a b : Finset I → ℕ) :
    variation (diff a b) = (∑ u, a u) + ∑ u, b u ↔ ∀ u, a u = 0 ∨ b u = 0 := by
  have le (u : Finset I) (_ : u ∈ Finset.univ) : (diff a b u).natAbs ≤ a u + b u := by
    unfold diff
    omega
  rw [variation, ← Finset.sum_add_distrib, Finset.sum_eq_sum_iff_of_le le]
  simp only [Finset.mem_univ, forall_const, diff]
  exact forall_congr' fun u => by omega

variable [DecidableEq I]

theorem balanced_iff (a b : Finset I → ℕ) :
    upper (diff a b) ∅ = 0 ↔ (∑ u, a u) = ∑ u, b u := by
  simp [upper, diff, Finset.sum_sub_distrib, ← Nat.cast_sum, sub_eq_zero]

theorem variation_eq (a b : Finset I → ℕ) (disj : ∀ u, a u = 0 ∨ b u = 0)
    (bal : upper (diff a b) ∅ = 0) :
    variation (diff a b) = 2 * ∑ u, a u := by
  rw [(variation_eq_iff a b).mpr disj, ← (balanced_iff a b).mp bal, two_mul]

theorem realize (m : Finset I → ℤ) (bal : upper m ∅ = 0) :
    ∃ a b : Finset I → ℕ, diff a b = m ∧ (∀ u, a u = 0 ∨ b u = 0) ∧
      2 * (∑ u, a u) = variation m ∧ 2 * (∑ u, b u) = variation m := by
  let a (u : Finset I) := (m u).toNat
  let b (u : Finset I) := (-m u).toNat
  have eq : diff a b = m := by
    funext u
    unfold diff a b
    omega
  have disj (u : Finset I) : a u = 0 ∨ b u = 0 := by
    unfold a b
    omega
  have zero : upper (diff a b) ∅ = 0 := eq.symm ▸ bal
  have size := variation_eq a b disj zero
  rw [eq] at size
  refine ⟨a, b, eq, disj, size.symm, ?_⟩
  rw [← (balanced_iff a b).mp zero, size]

end Witness.Incidence

#print axioms Witness.Incidence.diff
#print axioms Witness.Incidence.variation_le
#print axioms Witness.Incidence.variation_eq_iff
#print axioms Witness.Incidence.balanced_iff
#print axioms Witness.Incidence.variation_eq
#print axioms Witness.Incidence.realize
