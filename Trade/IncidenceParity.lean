import Trade.IncidenceBase

/-! The parity transform is a subset sum of signed upper incidences.
The triangular change of coordinates preserves divisibility by any integer. -/
namespace Witness.Incidence
variable {I : Type} [Fintype I] [DecidableEq I]

def parity (m : Finset I → ℤ) (s : Finset I) : ℤ :=
  ∑ u : Finset I, (-1 : ℤ) ^ (s ∩ u).card * m u

theorem parity_expand (m : Finset I → ℤ) (s : Finset I) :
    parity m s = ∑ t ∈ s.powerset, (-2 : ℤ)^t.card * upper m t := by
  simp only [parity,upper,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm (s := s.powerset)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have cut : s.powerset.filter (fun t => t ⊆ u) = (s ∩ u).powerset := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_inter_iff]
  rw [← Finset.sum_filter,cut,← Finset.sum_mul]
  have expand := Finset.prod_one_add (f := fun _ : I => (-2 : ℤ)) (s ∩ u)
  simp only [Finset.prod_const,show (1 : ℤ) + -2 = -1 by decide] at expand
  rw [expand]

private theorem negate_power {r a b : ℤ} {n : ℕ} (h : r ∣ a^n * b) :
    r ∣ (-a)^n * b := by
  rw [← neg_one_mul a,mul_pow,mul_assoc]
  exact dvd_mul_of_dvd_right h _

theorem parity_dvd_iff (m : Finset I → ℤ) (r : ℤ) :
    (∀ s : Finset I, r ∣ (2 : ℤ)^s.card * upper m s) ↔
      ∀ s : Finset I, r ∣ parity m s := by
  constructor
  · intro h s
    rw [parity_expand]
    exact Finset.dvd_sum fun t _ => negate_power (h t)
  · intro h s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have total := h s
      rw [parity_expand,← Finset.sum_erase_add _ _ (Finset.mem_powerset_self s)] at total
      have lower : r ∣ ∑ t ∈ s.powerset.erase s, (-2 : ℤ)^t.card * upper m t := by
        refine Finset.dvd_sum fun t ht => ?_
        obtain ⟨ne,sub⟩ := Finset.mem_erase.mp ht
        exact negate_power (ih t (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp sub,ne⟩))
      have last := dvd_sub total lower
      rw [add_sub_cancel_left] at last
      simpa only [neg_neg] using negate_power last

theorem dyadic_iff (m : Finset I → ℤ) (d : ℕ) :
    dyadic m d ↔ ∀ s : Finset I, (2 : ℤ)^d ∣ parity m s :=
  parity_dvd_iff m ((2 : ℤ)^d)

end Witness.Incidence

#print axioms Witness.Incidence.parity
#print axioms Witness.Incidence.parity_expand
#print axioms Witness.Incidence.parity_dvd_iff
#print axioms Witness.Incidence.dyadic_iff
