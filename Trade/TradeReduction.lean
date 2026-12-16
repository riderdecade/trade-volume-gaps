import Trade.TradeWalsh

/-! Positive set readings suffice for signed Walsh divisibility. -/

noncomputable section
open scoped Classical

namespace Collision.Trade

open NatOps

variable {I Y : Type*} (q : I → Y → Bool) (T U : (Y → ℕ) →+ ℕ)

/-- The indicator of simultaneous positive answers to a set of distinct questions. -/
def positiveCylinder (E : Finset I) (y : Y) : ℕ :=
  if ∀ i ∈ E, q i y = true then 1 else 0

def AgreesOnPositive (k : ℕ) : Prop :=
  ∀ E : Finset I, E.card ≤ k → T (positiveCylinder q E) = U (positiveCylinder q E)

/-- For a finitely supported row, a positive reading counts matching points with multiplicities. -/
theorem expand_positive {s : Finset Y} (hs : Supported T s) (E : Finset I) :
    T (positiveCylinder q E) =
      ∑ y ∈ s.filter (fun y => ∀ i ∈ E, q i y = true), T (delta y) := by
  rw [expand T hs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ∀ i ∈ E, q i y = true <;> simp [positiveCylinder, h]

/-- Conjunction removes repeated positive literals and a negative literal splits a reading. -/
theorem agrees_of_positive {k : ℕ} (a : AgreesOnPositive q T U k) : Agrees q T U k := by
  have agrees (w : List (I × Bool)) (E : Finset I) (budget : E.card + w.length ≤ k) :
      T (fun y => positiveCylinder q E y * cylinder q w y) =
        U (fun y => positiveCylinder q E y * cylinder q w y) := by
    induction w generalizing E with
    | nil => simpa [cylinder] using a E (by simpa using budget)
    | cons literal w ih =>
      obtain ⟨i, b⟩ := literal
      have insert_budget : (insert i E).card + w.length ≤ k := by
        have h := Finset.card_insert_le i E
        simp only [List.length_cons] at budget
        omega
      have positive := ih (insert i E) insert_budget
      cases b with
      | true =>
        have combine : (fun y => positiveCylinder q E y * cylinder q ((i, true) :: w) y) =
            fun y => positiveCylinder q (insert i E) y * cylinder q w y := by
          funext y
          cases h : q i y <;> simp [positiveCylinder, cylinder, h]
        simpa only [combine] using positive
      | false =>
        have remainder := ih E (by simp only [List.length_cons] at budget; omega)
        have partition :
            (fun y => positiveCylinder q E y * cylinder q ((i, false) :: w) y) +
                (fun y => positiveCylinder q (insert i E) y * cylinder q w y) =
              fun y => positiveCylinder q E y * cylinder q w y := by
          funext y
          cases h : q i y <;> simp [positiveCylinder, cylinder, h]
        have eqT := congrArg T partition
        have eqU := congrArg U partition
        rw [map_add] at eqT eqU
        omega
  intro w hw
  simpa [positiveCylinder] using agrees w ∅ (by simpa using hw)

theorem signed_grid_of_positive {k : ℕ} {s : Finset Y} (hs : Supported T s) (ht : Supported U s)
    (a : AgreesOnPositive q T U k) (v : List I) :
    (2 : ℤ) ^ (k + 1) ∣
      ∑ y ∈ s, Walsh.sign q v y * ((T (delta y) : ℤ) - (U (delta y) : ℤ)) :=
  Walsh.signed_grid q T U hs ht (agrees_of_positive q T U a) v

/-- On disjoint positive supports the difference has total variation equal to the sum of masses. -/
theorem absolute_mass {s : Finset Y} (hs : Supported T s) (ht : Supported U s)
    (disj : Disjoint (positiveSupport T s) (positiveSupport U s)) :
    ∑ y ∈ s, ((T (delta y) : ℤ) - (U (delta y) : ℤ)).natAbs = T 1 + U 1 := by
  have pointwise (y : Y) :
      ((T (delta y) : ℤ) - (U (delta y) : ℤ)).natAbs = T (delta y) + U (delta y) := by
    by_cases hT : T (delta y) = 0
    · simp [hT]
    · have hU : U (delta y) = 0 := by
        by_contra hU
        exact Finset.disjoint_left.mp disj
          ((mem_positiveSupport T hs y).mpr (Nat.pos_of_ne_zero hT))
          ((mem_positiveSupport U ht y).mpr (Nat.pos_of_ne_zero hU))
      simp [hU]
  simp only [pointwise, Finset.sum_add_distrib, expand T hs 1, expand U ht 1,
    Pi.one_apply, one_mul]

theorem absolute_mass_of_positive {k : ℕ} {s : Finset Y} (hs : Supported T s) (ht : Supported U s)
    (disj : Disjoint (positiveSupport T s) (positiveSupport U s)) (a : AgreesOnPositive q T U k) :
    ∑ y ∈ s, ((T (delta y) : ℤ) - (U (delta y) : ℤ)).natAbs = 2 * T 1 := by
  rw [absolute_mass T U hs ht disj, ← total q (agrees_of_positive q T U a), two_mul]

end Collision.Trade

#print axioms Collision.Trade.positiveCylinder
#print axioms Collision.Trade.AgreesOnPositive
#print axioms Collision.Trade.expand_positive
#print axioms Collision.Trade.agrees_of_positive
#print axioms Collision.Trade.signed_grid_of_positive
#print axioms Collision.Trade.absolute_mass
#print axioms Collision.Trade.absolute_mass_of_positive
