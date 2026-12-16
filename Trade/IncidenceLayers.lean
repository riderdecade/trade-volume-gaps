import Trade.IncidenceBase

/-! Vanishing of upper sums descends from a consecutive band of ranks.
Multiplication by the signed difference from a chosen rank removes that
layer of the support and shortens the required band by one. -/
namespace Witness.Incidence
variable {I : Type} [Fintype I] [DecidableEq I]

def dropLayer (m : Finset I → ℤ) (k : ℕ) (u : Finset I) : ℤ :=
  ((u.card : ℤ) - k) * m u

theorem upper_dropLayer (m : Finset I → ℤ) (k : ℕ) (s : Finset I) :
    upper (dropLayer m k) s = ((s.card : ℤ) - k) * upper m s +
      ∑ i ∈ Finset.univ \ s, upper m (insert i s) := by
  unfold upper
  rw [Finset.mul_sum,Finset.sum_comm (s := Finset.univ \ s),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : s ⊆ u
  · have filter : (Finset.univ \ s).filter (fun i => i ∈ u) = u \ s := by
      ext i
      simp [and_comm]
    simp only [dropLayer,Finset.insert_subset_iff,h,and_true,ite_true]
    rw [← Finset.sum_filter,filter,Finset.sum_const,nsmul_eq_mul,← add_mul,
      Finset.card_sdiff_of_subset h]
    congr 1
    have := Finset.card_le_card h
    omega
  · simp [Finset.insert_subset_iff,h]

theorem descend (m : Finset I → ℤ) (w : Finset ℕ) (t : ℕ)
    (layers : ∀ u, m u ≠ 0 → u.card ∈ w) (above : ∀ k ∈ w, t ≤ k)
    (zero : ∀ s : Finset I, t ≤ s.card → s.card < t + w.card → upper m s = 0) :
    ∀ s : Finset I, s.card ≤ t → upper m s = 0 := by
  induction w using Finset.induction_on generalizing m with
  | empty =>
    have all (u : Finset I) : m u = 0 := by
      by_contra nz
      exact Finset.notMem_empty _ (layers u nz)
    intro s _
    simp [upper,all]
  | @insert k w hk ih =>
    have size := Finset.card_insert_of_notMem hk
    have high := above k (Finset.mem_insert_self _ _)
    have support (u : Finset I) (nz : dropLayer m k u ≠ 0) : u.card ∈ w := by
      have old : m u ≠ 0 := fun e => nz (by simp [dropLayer,e])
      rcases Finset.mem_insert.mp (layers u old) with e|mem
      · exact (nz (by simp [dropLayer,e])).elim
      · exact mem
    have short (s : Finset I) (lo : t ≤ s.card) (hi : s.card < t + w.card) :
        upper (dropLayer m k) s = 0 := by
      rw [upper_dropLayer,zero s lo (by omega),mul_zero,zero_add]
      apply Finset.sum_eq_zero
      intro i h
      have inc := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp h).2
      exact zero _ (by omega) (by omega)
    have low := ih (dropLayer m k) support (fun j hj => above j (Finset.mem_insert_of_mem hj)) short
    suffices aux : ∀ d : ℕ, ∀ s : Finset I, s.card + d = t → upper m s = 0 from
      fun s hs => aux (t-s.card) s (by omega)
    intro d
    induction d with
    | zero =>
      intro s hs
      exact zero s (by omega) (by omega)
    | succ d prev =>
      intro s hs
      have eq := low s (by omega)
      have neighbors : (∑ i ∈ Finset.univ \ s, upper m (insert i s)) = 0 := by
        apply Finset.sum_eq_zero
        intro i h
        have inc := Finset.card_insert_of_notMem (Finset.mem_sdiff.mp h).2
        exact prev _ (by omega)
      rw [upper_dropLayer,neighbors,add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left (by omega)

end Witness.Incidence
#print axioms Witness.Incidence.dropLayer
#print axioms Witness.Incidence.upper_dropLayer
#print axioms Witness.Incidence.descend
