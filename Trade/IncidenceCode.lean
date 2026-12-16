import Trade.IncidenceBase
import Trade.WalshBasic

noncomputable section
namespace Witness.Incidence
open BinaryWalsh
variable {I : Type} [Fintype I] [DecidableEq I]

def code (I : Type) [Fintype I] [DecidableEq I] : Finset I ≃ (I → F) where
  toFun u i := if i ∈ u then 1 else 0
  invFun v := Finset.univ.filter (fun i => v i = 1)
  left_inv u := by ext i; simp
  right_inv v := by
    funext i
    rcases bit (v i) with h|h <;> simp [h]

def atom (i : I) := code I {i}

def frequency (p : Module.Dual F (I → F)) : Finset I :=
  Finset.univ.filter (fun i => p (atom i) = 1)

def probe (s : Finset I) : Module.Dual F (I → F) where
  toFun v := ∑ i ∈ s, v i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum]

theorem frequency_probe (s : Finset I) : frequency (probe s) = s := by
  ext i
  simp [frequency,probe,atom,code]

theorem character (p : Module.Dual F (I → F)) (u : Finset I) :
    chi p (code I u) = (-1 : ℚ) ^ (frequency p ∩ u).card := by
  induction u using Finset.induction_on with
  | empty =>
    have h : code I ∅ = 0 := by ext i; simp [code]
    simp [h,chi]
  | @insert i u hi ih =>
    have e : code I (insert i u) = atom i + code I u := by
      funext j
      by_cases h : j = i
      · subst j; simp [atom,code,hi]
      · simp [atom,code,h]
    rw [e,chi_add_right,ih]
    rcases bit (p (atom i)) with h|h
    · have he : frequency p ∩ insert i u = frequency p ∩ u := by
        ext j
        by_cases e' : j = i
        · subst j; simp [frequency,h]
        · simp [e']
      rw [he]
      simp [chi,h]
    · have he : frequency p ∩ insert i u = insert i (frequency p ∩ u) := by
        ext j
        by_cases e' : j = i
        · subst j; simp [frequency,h]
        · simp [e']
      rw [he,Finset.card_insert_of_notMem (by simp [hi]),pow_succ']
      simp [chi,h]

def scaled (m : Finset I → ℤ) (d : ℕ) (v : I → F) : ℚ :=
  (m ((code I).symm v) : ℚ) / 2^d

theorem scaled_mass (m : Finset I → ℤ) (d : ℕ) :
    mass (scaled m d) = (variation m : ℚ) / 2^d := by
  rw [mass, ← Equiv.sum_comp (code I),variation,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e (n : ℤ) : (n.natAbs : ℚ) = |(n : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  simp only [scaled,Equiv.symm_apply_apply,div_eq_mul_inv,abs_mul,e,
    abs_of_pos (inv_pos.mpr (pow_pos (by decide : (0:ℚ) < 2) d))]

end Witness.Incidence

#print axioms Witness.Incidence.code
#print axioms Witness.Incidence.atom
#print axioms Witness.Incidence.frequency
#print axioms Witness.Incidence.probe
#print axioms Witness.Incidence.frequency_probe
#print axioms Witness.Incidence.character
#print axioms Witness.Incidence.scaled
#print axioms Witness.Incidence.scaled_mass
