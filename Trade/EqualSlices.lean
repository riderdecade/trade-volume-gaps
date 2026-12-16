import Trade.SparseProbe
import Mathlib.Data.Finset.Card

/-! A uniform partition after deletion of two distinguished points.
The size of every untouched block is observable. -/
namespace Collision
open scoped Classical
noncomputable section

variable {C : Type*} (E : C → C → Prop)

/-- Outside two prescribed blocks some pair still admits a comparison. -/
def AvoidsTwo : Prop :=
  ∀ i j : C, ∃ p q : C, E p q ∧ i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q

theorem avoidsTwo_of_matching [Fintype C] (big : 5 ≤ Fintype.card C)
    (dense : ∀ a b c : C, a ≠ b → a ≠ c → b ≠ c → E a b ∨ E a c) :
    AvoidsTwo E := by
  intro i j
  let R := (Finset.univ : Finset C) \ {i,j}
  have r : 3 ≤ R.card := by
    have h : ({i,j} : Finset C).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have g := Finset.le_card_sdiff (t := (Finset.univ : Finset C)) (s := {i,j})
    rw [Finset.card_univ] at g
    dsimp only [R]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (R.erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((R.erase a).erase b).card by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  simp only [Finset.mem_erase] at hb hc
  have outside (x : C) (hx : x ∈ R) : i ≠ x ∧ j ≠ x := by
    simp [R] at hx
    exact ⟨Ne.symm hx.1, Ne.symm hx.2⟩
  obtain ⟨ia, ja⟩ := outside _ ha
  rcases dense a b c (Ne.symm hb.1) (Ne.symm hc.2.1) (Ne.symm hc.1) with e|e
  · obtain ⟨ib, jb⟩ := outside _ hb.2
    exact ⟨a,b,e,ia,ib,ja,jb⟩
  · obtain ⟨ic, jc⟩ := outside _ hc.2.2
    exact ⟨a,c,e,ia,ic,ja,jc⟩

/-- A slice reports the common size of all uncut blocks, and its cells
partition what remains of the first distinguished block. -/
def UniformSlices (size : C → ℕ) : Prop :=
  ∀ p q, E p q → ∃ t : ℕ, t ∣ size p - 1 ∧ ∀ i, i ≠ p → i ≠ q → size i = t

theorem singleton_of_slices (rich : AvoidsTwo E) (size : C → ℕ)
    (positive : ∀ i, 0 < size i) (slices : UniformSlices E size) :
    ∀ i, size i = 1 := by
  have same (i j : C) : size i = size j := by
    obtain ⟨p,q,e,ip,iq,jp,jq⟩ := rich i j
    obtain ⟨t,_,eq⟩ := slices p q e
    rw [eq i ip iq, eq j jp jq]
  intro i
  obtain ⟨p,q,e,ip,iq,_,_⟩ := rich i i
  obtain ⟨t,dvd,eq⟩ := slices p q e
  rw [← eq i ip iq, ← same i p] at dvd
  have pos := positive i
  by_contra ne
  have h := Nat.le_of_dvd (show 0 < size i - 1 by omega) dvd
  omega
end
end Collision
#print axioms Collision.avoidsTwo_of_matching
#print axioms Collision.singleton_of_slices
