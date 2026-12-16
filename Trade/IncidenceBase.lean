import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic

namespace Witness.Incidence
variable {I : Type} [Fintype I] [DecidableEq I]

def upper (m : Finset I → ℤ) (s : Finset I) : ℤ :=
  ∑ u : Finset I, if s ⊆ u then m u else 0

def variation (m : Finset I → ℤ) : ℕ := ∑ u, (m u).natAbs

def dyadic (m : Finset I → ℤ) (d : ℕ) : Prop :=
  ∀ s : Finset I, (2 : ℤ)^d ∣ (2 : ℤ)^s.card * upper m s

def unitMass (t : Finset I) (u : Finset I) : ℤ := if u = t then 1 else 0

end Witness.Incidence
#print axioms Witness.Incidence.upper
#print axioms Witness.Incidence.variation
#print axioms Witness.Incidence.dyadic
#print axioms Witness.Incidence.unitMass
