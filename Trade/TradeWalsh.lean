import Trade.SparseProbe
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-! Signed probes for two counting laws with the same low-order readings. -/
noncomputable section
open scoped Classical
namespace Collision.Walsh
open NatOps

variable {I Y : Type*} (q : I → Y → Bool) (T U : (Y → ℕ) →+ ℕ)

/-- Read a signed product by repeatedly replacing a negative sign with 1 - 2b. -/
def probe : List I → List (I × Bool) → ℤ
  | [], w => T (cylinder q w)
  | i :: v, w => probe v w - 2 * probe v ((i,true) :: w)

def sign : List I → Y → ℤ
  | [], _ => 1
  | i :: v, y => (if q i y = true then -1 else 1) * sign v y

theorem expand_probe {s : Finset Y} (hs : Supported T s) (v : List I) (w : List (I × Bool)) :
    probe q T v w =
      ∑ y ∈ s, sign q v y * (cylinder q w y : ℤ) * (T (delta y) : ℤ) := by
  induction v generalizing w with
  | nil =>
    rw [probe, expand T hs]
    simp [sign]
  | cons i v ih =>
    rw [probe, ih, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases e : q i y <;> simp [sign, cylinder, e]
    ring

theorem grid {k : ℕ} (a : Agrees q T U k) (v : List I) (w : List (I × Bool))
    (r : ℕ) (budget : w.length + r ≤ k+1) :
    (2 : ℤ)^r ∣ probe q T v w - probe q U v w := by
  induction v generalizing w r with
  | nil =>
    by_cases e : r = 0
    · simp [e]
    rw [probe, probe, a w (by omega), sub_self]
    exact dvd_zero _
  | cons i v ih =>
    cases r with
    | zero => simp
    | succ r =>
      have b := ih w (r+1) budget
      have c := ih ((i,true)::w) r (by simp; omega)
      have d : (2 : ℤ)^(r+1) ∣ 2 * (probe q T v ((i,true)::w) - probe q U v ((i,true)::w)) := by
        rw [pow_succ']
        exact mul_dvd_mul_left _ c
      rw [probe, probe]
      convert dvd_sub b d using 1
      ring

theorem signed_grid {k : ℕ} {s : Finset Y} (hs : Supported T s) (ht : Supported U s)
    (a : Agrees q T U k) (v : List I) :
    (2 : ℤ)^(k+1) ∣ ∑ y ∈ s, sign q v y * ((T (delta y) : ℤ) - (U (delta y) : ℤ)) := by
  have h := grid q T U a v [] (k+1) (by simp)
  rw [expand_probe q T hs, expand_probe q U ht, ← Finset.sum_sub_distrib] at h
  simpa [cylinder, mul_sub] using h

theorem nontrivial_mass {s t : Finset Y} (hs : Supported T s) (ht : Supported U t)
    (sep : Separates q) {k : ℕ} (a : Agrees q T U k) (diff : T ≠ U) :
    2^k ≤ T 1 ∧ T 1 = U 1 :=
  ⟨(ambiguity q sep (positiveSupport_supported T hs) ht diff a).trans
    (positiveSupport_card_le T hs), total q a⟩

end Collision.Walsh
#print axioms Collision.Walsh.expand_probe
#print axioms Collision.Walsh.grid
#print axioms Collision.Walsh.signed_grid
#print axioms Collision.Walsh.nontrivial_mass
