import Trade.FaceChart
import Trade.IncidenceMeet

/-! Expand actual chart fibres in the basis of principal downsets.
The product records equality of the input during gluing. -/
noncomputable section
open scoped Classical
namespace Witness.Incidence
open Chart Face
variable {I : Type} [Fintype I] [DecidableEq I]
  {P Q : Chart.{0,0} (Finset I)} (f : Hom P (inputs I)) (g : Hom Q (inputs I))

def row (x s : Finset I) : ℤ := if hit f s x then 1 else 0

def expansion (x : Finset I) := coeff (row f x)

theorem read (x : Finset I) : upper (expansion f x) = row f x := upper_coeff _

theorem product (x : Finset I) :
    expansion (merge f g) x = meet (expansion f x) (expansion g x) := by
  apply upper_injective
  funext s
  rw [read,upper_meet,read,read,row,hit_merge,row,row]
  by_cases h : hit f s x <;> simp [h]

theorem idempotent (x : Finset I) : meet (expansion f x) (expansion f x) = expansion f x := by
  apply upper_injective
  funext s
  rw [upper_meet,read,row]
  split <;> decide

theorem rule_expansion (A : Rule I) (x : Finset I) :
    expansion (label A) x = unitMass (A x) := by
  apply upper_injective
  funext s
  rw [read,upper_mass,row]
  simp only [label_presents A s x]

/-- First match the two sides over the same input, then sum. -/
def total (w : Finset I → ℤ) (s : Finset I) := ∑ x, row f x s * w x

def normal (w : Finset I → ℤ) := coeff (total f w)

theorem decode (w : Finset I → ℤ) : upper (normal f w) = total f w := upper_coeff _

theorem normal_fibre (w : Finset I → ℤ) (u : Finset I) :
    normal f w u = ∑ x, expansion f x u * w x := by
  simp only [normal,coeff,total,expansion,Finset.mul_sum,Finset.sum_mul,ite_mul,zero_mul,
    mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : u ⊆ t <;> simp [h]

theorem join_normal (w : Finset I → ℤ) (u : Finset I) :
    normal (merge f g) w u = ∑ x, meet (expansion f x) (expansion g x) u * w x := by
  simp_rw [normal_fibre,product]

theorem rule_total (A : Rule I) (w : Finset I → ℤ) :
    total (label A) w = evaluates A w := by
  funext s
  apply Finset.sum_congr rfl
  intro x _
  simp only [row,label_presents A s x]
  split <;> simp_all

theorem identity (w : Finset I → ℤ) : normal (label id) w = w := by
  rw [normal,rule_total]
  exact coeff_upper w

theorem optimal (w : Finset I → ℤ) {Y : Type} [Fintype Y] (A : Y → Finset I) (a : Y → ℤ)
    (h : evaluates A a = total f w) :
    variation (normal f w) ≤ ∑ y, (a y).natAbs := by
  rw [normal,← h]
  exact cost_le A a

theorem rebuild (w : Finset I → ℤ) :
    total (label id) (normal f w) = total f w := by
  rw [rule_total,normal,attained]

end Witness.Incidence

#print axioms Witness.Incidence.row
#print axioms Witness.Incidence.expansion
#print axioms Witness.Incidence.read
#print axioms Witness.Incidence.product
#print axioms Witness.Incidence.idempotent
#print axioms Witness.Incidence.rule_expansion
#print axioms Witness.Incidence.total
#print axioms Witness.Incidence.normal
#print axioms Witness.Incidence.decode
#print axioms Witness.Incidence.normal_fibre
#print axioms Witness.Incidence.join_normal
#print axioms Witness.Incidence.rule_total
#print axioms Witness.Incidence.identity
#print axioms Witness.Incidence.optimal
#print axioms Witness.Incidence.rebuild
