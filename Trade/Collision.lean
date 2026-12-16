import Trade.NatOps
import Mathlib.Data.Finset.Card

noncomputable section
open scoped Classical
namespace Collision
open NatOps

variable {Y : Type*} (T : (Y → ℕ) →+ ℕ)

def miss (s : Finset Y) : Y → ℕ := fun y => if y ∈ s then 0 else 1

def Supported (s : Finset Y) : Prop := T (miss s) = 0

theorem monotone {f g : Y → ℕ} (h : ∀ y, f y ≤ g y) : T f ≤ T g := by
  have eq : f + (g - f) = g := by
    funext y
    exact Nat.add_sub_of_le (h y)
  have e := congrArg T eq
  rw [map_add] at e
  exact (Nat.le_add_right _ _).trans_eq e

/-- A null set is invisible even to unbounded probes. Compare n g with g² + n². -/
theorem kill {s : Finset Y} (h : Supported T s) (g : Y → ℕ) (hg : ∀ y ∈ s, g y = 0) :
    T g = 0 := by
  let u := fun y => g y * g y
  let n := T u + 1
  have H : T (n • g) ≤ T (u + (n * n) • miss s) := by
    apply monotone
    intro y
    simp only [Pi.smul_apply, Pi.add_apply, miss]
    simp only [nsmul_eq_mul, Nat.cast_id]
    by_cases hy : y ∈ s
    · simp [hg y hy]
    rw [ite_eq_right hy, mul_one]
    rcases le_total n (g y) with hle | hle
    · exact (Nat.mul_le_mul_right (g y) hle).trans (Nat.le_add_right _ _)
    · exact (Nat.mul_le_mul_left n hle).trans (Nat.le_add_left _ _)
  unfold Supported at h
  rw [map_nsmul, map_add, map_nsmul, h, nsmul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, Nat.cast_id] at H
  by_contra hn
  have bad : T u + 1 ≤ T u := (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn)).trans H
  exact Nat.not_succ_le_self _ bad

theorem expand {s : Finset Y} (hs : Supported T s) (g : Y → ℕ) :
    T g = ∑ y ∈ s, g y * T (delta y) := by
  let h := fun y => if y ∈ s then 0 else g y
  have part : g = h + ∑ y ∈ s, g y • delta y := by
    funext a
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, delta]
    by_cases ha : a ∈ s <;> simp [h, ha]
  calc
    _ = T (h + ∑ y ∈ s, g y • delta y) := congrArg T part
    _ = _ := by
      rw [map_add, kill T hs h (by intro a ha; simp [h,ha]), zero_add, map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_nsmul, nsmul_eq_mul, Nat.cast_id]

theorem reflected (s : Finset Y) :
    Supported T s ↔ ∀ g : Y → ℕ, T g = ∑ y ∈ s, g y * T (delta y) := by
  refine ⟨fun h => expand T h, fun h => ?_⟩
  unfold Supported
  rw [h]
  exact Finset.sum_eq_zero fun y hy => by simp [miss, hy]

/-- Weight of ordered observations avoiding repeats and a forbidden finite set.
This only uses the action on natural-valued functions. -/
def distinct : ℕ → Finset Y → ℕ
  | 0, _ => 1
  | n+1, F => T (fun y => if y ∈ F then 0 else distinct n (insert y F))

theorem criterion (k : ℕ) (F : Finset Y) :
    distinct T (k+1) F = 0 ↔ ∃ s : Finset Y, s.card ≤ k ∧ Supported T (s ∪ F) := by
  induction k generalizing F with
  | zero =>
    simp only [distinct]
    constructor
    · intro h
      exact ⟨∅, le_rfl, by rw [Finset.empty_union]; exact h⟩
    · rintro ⟨s, h, hs⟩
      have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      rw [e, Finset.empty_union] at hs
      exact hs
  | succ k ih =>
    rw [distinct]
    constructor
    · intro h
      by_contra fail
      have zero : Supported T F := by
        apply Nat.eq_zero_of_le_zero
        apply le_trans _ (le_of_eq h)
        apply monotone
        intro y
        by_cases hy : y ∈ F
        · simp [miss, hy]
        rw [ite_eq_right hy]
        change (if y ∈ F then 0 else 1) ≤ _
        rw [ite_eq_right hy]
        apply Nat.pos_of_ne_zero
        intro z
        obtain ⟨s, size, cover⟩ := (ih (insert y F)).mp z
        apply fail
        refine ⟨insert y s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ size), ?_⟩
        rwa [show insert y s ∪ F = s ∪ insert y F by ext a; simp]
      exact fail ⟨∅, Nat.zero_le _, by rwa [Finset.empty_union]⟩
    · rintro ⟨s, size, cover⟩
      apply kill T cover
      intro y hy
      by_cases h : y ∈ F
      · simp [h]
      rw [ite_eq_right h]
      apply (ih _).mpr
      have ys := (Finset.mem_union.mp hy).resolve_right h
      refine ⟨s.erase y, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem ys]; omega
      · rwa [show s.erase y ∪ insert y F = s ∪ F by
          ext a
          by_cases e : a = y <;> simp [e, ys]]

theorem support_iff (k : ℕ) :
    distinct T (k+1) ∅ = 0 ↔
      ∃ s : Finset Y, s.card ≤ k ∧ ∀ g : Y → ℕ, T g = ∑ y ∈ s, g y * T (delta y) := by
  simp only [criterion, Finset.union_empty, reflected]

end Collision

#print axioms Collision.monotone
#print axioms Collision.kill
#print axioms Collision.expand
#print axioms Collision.reflected
#print axioms Collision.criterion
#print axioms Collision.support_iff
