import Trade.IncidenceInverse

/-! Extremal examples for the integral upper transform. A single spike
gives constant absolute mass on a powerset. For two spikes on the same
level the signs agree throughout the intersection of their powersets. -/
namespace Witness.Incidence
variable {I : Type} [Fintype I] [DecidableEq I]

def spike (s : Finset I) (z : ℤ) (u : Finset I) : ℤ := if u = s then z else 0

theorem coeff_spike (s : Finset I) (z : ℤ) (u : Finset I) :
    coeff (spike s z) u = if u ⊆ s then (-1 : ℤ)^(s.card-u.card) * z else 0 := by
  rw [coeff,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp [spike]
  · intro v _ ne
    simp [spike,ne]

theorem spike_mass (s : Finset I) (z : ℤ) (u : Finset I) :
    (coeff (spike s z) u).natAbs = if u ⊆ s then z.natAbs else 0 := by
  rw [coeff_spike]
  split <;> simp [Int.natAbs_mul,Int.natAbs_pow]

theorem spike_cost (s : Finset I) (z : ℤ) :
    variation (coeff (spike s z)) = 2^s.card * z.natAbs := by
  have eq : Finset.univ.filter (fun u => u ⊆ s) = s.powerset := by ext; simp
  simp only [variation,spike_mass,← Finset.sum_filter,eq,Finset.sum_const,
    Finset.card_powerset,nsmul_eq_mul,Nat.cast_id]

theorem spike_test (s : Finset I) (z : ℤ) (d : ℕ) :
    dyadic (coeff (spike s z)) d ↔ (2 : ℤ)^d ∣ (2 : ℤ)^s.card*z := by
  unfold dyadic
  rw [upper_coeff]
  constructor
  · intro h
    simpa [spike] using h s
  · intro h u
    by_cases eq : u = s
    · simpa [eq,spike] using h
    · simp [spike,eq]

private theorem coeff_diff (f g : Finset I → ℤ) (u : Finset I) :
    coeff (fun v => f v - g v) u = coeff f u - coeff g u := by
  unfold coeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split <;> simp [mul_sub]

theorem spike_diff_weight (s t : Finset I) (z : ℤ) (eq : s.card = t.card) :
    variation (coeff (fun u => spike s z u - spike t z u)) +
      2 * (2^(s ∩ t).card * z.natAbs) = 2 * (2^s.card * z.natAbs) := by
  have total :
      variation (coeff (fun u => spike s z u - spike t z u)) +
        (variation (coeff (spike (s ∩ t) z)) + variation (coeff (spike (s ∩ t) z))) =
      variation (coeff (spike s z)) + variation (coeff (spike t z)) := by
    unfold variation
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [coeff_diff,coeff_spike,coeff_spike]
    by_cases hs : u ⊆ s <;> by_cases ht : u ⊆ t <;>
      simp [Finset.subset_inter_iff,hs,ht,eq,Int.natAbs_mul,Int.natAbs_pow,coeff_spike]
  simp only [spike_cost,eq] at total
  simpa only [two_mul,eq] using total

theorem spike_diff_cost (s t : Finset I) (eq : s.card = t.card) :
    variation (coeff (fun u => spike s 1 u - spike t 1 u)) +
      2 * 2^(s ∩ t).card = 2 * 2^s.card := by
  simpa using spike_diff_weight s t 1 eq

theorem spike_diff_test (s t : Finset I) (eq : s.card = t.card) :
    dyadic (coeff (fun u => spike s 1 u - spike t 1 u)) s.card := by
  unfold dyadic
  rw [upper_coeff]
  intro u
  by_cases hs : u = s
  · rw [hs]
    exact dvd_mul_right _ _
  by_cases ht : u = t
  · rw [ht,eq]
    exact dvd_mul_right _ _
  simp [spike,hs,ht]

end Witness.Incidence

#print axioms Witness.Incidence.spike
#print axioms Witness.Incidence.coeff_spike
#print axioms Witness.Incidence.spike_mass
#print axioms Witness.Incidence.spike_cost
#print axioms Witness.Incidence.spike_test
#print axioms Witness.Incidence.spike_diff_weight
#print axioms Witness.Incidence.spike_diff_cost
#print axioms Witness.Incidence.spike_diff_test
