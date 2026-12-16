import Trade.IncidenceChart
import Trade.IncidenceSpectrum
import Trade.IncidenceLayers
import Trade.IncidenceReach

/-! A chart may have many witnesses representing the same input and need
not come from a deterministic rule. Read support once per input. -/
noncomputable section
namespace Witness.Incidence
open Chart Face
variable {I : Type} [Fintype I] [DecidableEq I]
  {P : Chart.{0,0} (Finset I)} (f : Hom P (inputs I)) (w : Finset I → ℤ)

def precision (d : ℕ) : Prop :=
  ∀ s : Finset I, (2:ℤ)^d ∣ (2:ℤ)^s.card * total f w s

theorem precision_iff (d : ℕ) : precision f w d ↔ dyadic (normal f w) d := by
  rw [dyadic,decode]
  rfl

theorem chart_gap (d : ℕ) (hd : 0 < d) (h : precision f w d)
    (pos : 0 < variation (normal f w)) (lt : variation (normal f w) < 2^(d+1)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ variation (normal f w) + 2^i = 2^(d+1) :=
  gap _ _ hd ((precision_iff f w d).mp h) pos lt

theorem consecutive (ranks : Finset ℕ) (t : ℕ)
    (layers : ∀ u, normal f w u ≠ 0 → u.card ∈ ranks)
    (above : ∀ k ∈ ranks, t ≤ k)
    (test : ∀ s : Finset I, t ≤ s.card → s.card < t + ranks.card → total f w s = 0) :
    ∀ s : Finset I, s.card < t + ranks.card → total f w s = 0 := by
  intro s h
  rcases le_total t s.card with a|a
  · exact test s a h
  · rw [← decode] at test ⊢
    exact descend _ ranks t layers above test s a

theorem layered_gap (ranks : Finset ℕ) (t : ℕ) (nonempty : ranks.Nonempty)
    (layers : ∀ u, normal f w u ≠ 0 → u.card ∈ ranks)
    (above : ∀ k ∈ ranks, t ≤ k)
    (test : ∀ s : Finset I, t ≤ s.card → s.card < t + ranks.card → total f w s = 0)
    (pos : 0 < variation (normal f w))
    (lt : variation (normal f w) < 2^(t+ranks.card+1)) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ t+ranks.card ∧
      variation (normal f w) + 2^i = 2^(t+ranks.card+1) := by
  have card := Finset.card_pos.mpr nonempty
  apply chart_gap f w (t+ranks.card) (by omega) _ pos lt
  apply (precision_iff _ _ _).mpr
  apply dyadic_of_zero
  rw [decode]
  exact consecutive f w ranks t layers above test

/-- For every permitted value the unrestricted realization can already
use the identity rule, with all low observations equal to zero exactly. -/
theorem chart_spectrum (d v : ℕ) (hd : 0 < d) (hv : 0 < v) (lt : v < 2^(d+1)) :
    (∃ w : Finset (Fin (2*d+1)) → ℤ,
      (∀ s : Finset (Fin (2*d+1)), s.card < d → total (label id) w s = 0) ∧
      variation (normal (label id) w) = v) ↔
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ d ∧ v + 2^i = 2^(d+1) := by
  constructor
  · rintro ⟨w,h,rfl⟩
    refine chart_gap (label id) w d hd ?_ hv lt
    apply (precision_iff _ _ _).mpr
    apply dyadic_of_zero
    rw [decode]
    exact h
  · rintro ⟨i,lo,hi,eq⟩
    obtain ⟨m,h,c⟩ := attain_value d i lo hi
    refine ⟨m,?_,by rw [identity];omega⟩
    rw [← decode, identity]
    exact h

end Witness.Incidence
#print axioms Witness.Incidence.precision
#print axioms Witness.Incidence.precision_iff
#print axioms Witness.Incidence.chart_gap
#print axioms Witness.Incidence.consecutive
#print axioms Witness.Incidence.layered_gap
#print axioms Witness.Incidence.chart_spectrum
