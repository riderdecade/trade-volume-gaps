import Trade.IncidenceFamily
import Trade.IncidencePositive

/-! A multilayer form of the repeated-block volume theorem.
The inputs remain multiplicities of actual subsets. -/
noncomputable section
namespace ChartTrade

open Witness Witness.Face Witness.Incidence
variable {I : Type} [Fintype I] [DecidableEq I]

def incidence (a : Finset I → ℕ) (s : Finset I) : ℕ :=
  ∑ u, if s ⊆ u then a u else 0

theorem read_counts (a b : Finset I → ℕ) (s : Finset I) :
    total (label id) (diff a b) s = 0 ↔ incidence a s = incidence b s := by
  rw [rule_total,evaluates,incidence,incidence]
  have e : (∑ u, if s ⊆ id u then diff a b u else 0) =
      ((∑ u, if s ⊆ u then a u else 0 : ℕ) : ℤ) -
      ((∑ u, if s ⊆ u then b u else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : s ⊆ u <;> simp [diff,h]
  rw [e,sub_eq_zero,Int.ofNat_inj]

theorem multi (ranks : Finset ℕ) (t : ℕ) (hr : ranks.Nonempty)
    (above : ∀ k ∈ ranks, t ≤ k) (a b : Finset I → ℕ)
    (layers : ∀ u, a u ≠ 0 ∨ b u ≠ 0 → u.card ∈ ranks)
    (disjoint : ∀ u, a u = 0 ∨ b u = 0)
    (test : ∀ s : Finset I, t ≤ s.card → s.card < t + ranks.card →
      incidence a s = incidence b s)
    (pos : 0 < ∑ u, a u) (lt : (∑ u, a u) < 2^(t+ranks.card)) :
    ∃ j < t+ranks.card, (∑ u, a u) + 2^j = 2^(t+ranks.card) := by
  have h : ∀ u, normal (label id) (diff a b) u ≠ 0 → u.card ∈ ranks := by
    rw [identity]
    intro u hu
    apply layers
    by_contra! z
    simp [diff,z] at hu
  have tests : ∀ s : Finset I, t ≤ s.card → s.card < t+ranks.card →
      total (label id) (diff a b) s = 0 :=
    fun s lo hi => (read_counts a b s).mpr (test s lo hi)
  have card := Finset.card_pos.mpr hr
  have empty := consecutive _ _ ranks t h above tests ∅ (by rw [Finset.card_empty];omega)
  rw [← decode,identity] at empty
  have norm : variation (normal (label id) (diff a b)) = 2 * (∑ u, a u) := by
    rw [identity]
    exact variation_eq a b disjoint empty
  obtain ⟨i,hi,le,e⟩ := layered_gap _ _ ranks t hr h above tests
    (by rw [norm];omega) (by rw [norm,pow_succ];omega)
  cases i with
  | zero => omega
  | succ j =>
    rw [norm,pow_succ,pow_succ] at e
    exact ⟨j,by omega,by omega⟩

theorem gaps {v k t : ℕ} (tk : t < k)
    (a b : Finset (Fin v) → ℕ)
    (fixed : ∀ B, a B ≠ 0 ∨ b B ≠ 0 → B.card = k)
    (disjoint : ∀ B, a B = 0 ∨ b B = 0)
    (balanced : ∀ E : Finset (Fin v), E.card = t →
      (∑ B : Finset (Fin v), if E ⊆ B then a B else 0) =
      (∑ B : Finset (Fin v), if E ⊆ B then b B else 0))
    (lo : 2^t < ∑ B, a B) (hi : ∑ B, a B < 2^(t+1)) :
    ∃ i < t, (∑ B, a B) = 2^(t+1) - 2^i := by
  have h : ∀ B, a B ≠ 0 ∨ b B ≠ 0 → B.card ∈ ({k} : Finset ℕ) := by
    intro B hb
    exact Finset.mem_singleton.mpr (fixed B hb)
  have tests : ∀ E : Finset (Fin v), t ≤ E.card → E.card < t + ({k} : Finset ℕ).card →
      incidence a E = incidence b E := by
    intro E l u
    rw [Finset.card_singleton] at u
    exact balanced E (by omega)
  obtain ⟨i,lt,e⟩ := multi {k} t (Finset.singleton_nonempty _)
    (by simp [tk.le]) a b h disjoint tests (by omega) (by simpa using hi)
  rw [Finset.card_singleton] at lt e
  have ne : i ≠ t := by
    intro he
    rw [he,pow_succ] at e
    omega
  exact ⟨i,by omega,by omega⟩

end ChartTrade
#print axioms ChartTrade.incidence
#print axioms ChartTrade.read_counts
#print axioms ChartTrade.multi
#print axioms ChartTrade.gaps
