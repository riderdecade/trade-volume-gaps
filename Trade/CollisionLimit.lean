import Trade.CollisionMass
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open scoped Classical
namespace Collision
variable {Y : Type*} (T : (Y → ℕ) →+ ℕ)

/-- Pointwise eventual equality passes through an arbitrary additive observation.
No uniformity or summability hypothesis is imposed. -/
theorem settle (f : ℕ → Y → ℕ) (g : Y → ℕ)
    (h : ∀ y, ∃ b, ∀ n ≥ b, f n y = g y) :
    ∃ b, ∀ n ≥ b, T (f n) = T g := by
  choose b hb using h
  let M := fun y => ∑ j ∈ Finset.range (b y), j * (f j y + g y)
  refine ⟨T M + 1, ?_⟩
  intro n hn
  have both (y : Y) : n * f n y ≤ n * g y + M y ∧ n * g y ≤ n * f n y + M y := by
    by_cases e : b y ≤ n
    · rw [hb _ _ e]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    have le : n * (f n y + g y) ≤ M y :=
      Finset.single_le_sum (f := fun j => j * (f j y + g y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_of_not_le e))
    rw [Nat.mul_add] at le
    omega
  have left : T (n • f n) ≤ T (n • g + M) := by
    apply monotone
    intro y
    simp only [Pi.add_apply, Pi.smul_apply]
    simpa only [nsmul_eq_mul, Nat.cast_id] using (both y).1
  have right : T (n • g) ≤ T (n • f n + M) := by
    apply monotone
    intro y
    simp only [Pi.add_apply, Pi.smul_apply]
    simpa only [nsmul_eq_mul, Nat.cast_id] using (both y).2
  simp only [map_add, map_nsmul] at left right
  simp only [nsmul_eq_mul, Nat.cast_id] at left right
  rcases lt_trichotomy (T (f n)) (T g) with a | a | a
  · have bad := Nat.mul_le_mul_left n (show T (f n) + 1 ≤ T g from a)
    rw [Nat.mul_add, Nat.mul_one] at bad
    omega
  · exact a
  · have bad := Nat.mul_le_mul_left n (show T g + 1 ≤ T (f n) from a)
    rw [Nat.mul_add, Nat.mul_one] at bad
    omega

variable {Z : ℕ → Type*} (p : ∀ n, Y → Z n)

def Resolves : Prop := ∀ a b : Y, a ≠ b → ∃ m, ∀ n ≥ m, p n a ≠ p n b

theorem image_eventually (sep : Resolves p) (F : Finset Y) (y : Y) :
    ∃ m, ∀ n ≥ m, p n y ∈ F.image (p n) ↔ y ∈ F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert z F _ ih =>
    by_cases eq : z = y
    · subst z
      exact ⟨0, by simp⟩
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := sep y z (Ne.symm eq)
    refine ⟨max a b, fun n hn => ?_⟩
    have ⟨h1, h2⟩ := max_le_iff.mp hn
    simp [hb n h2, Ne.symm eq, ha n h1]

/-- A single test of any fixed order eventually gives the true value,
including multiplicities and arbitrary finite exclusions. -/
theorem distinct_limit (sep : Resolves p) (k : ℕ) (F : Finset Y) :
    ∃ m, ∀ n ≥ m, distinct (pushMeasure T (p n)) k (F.image (p n)) = distinct T k F := by
  induction k generalizing F with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ k ih =>
    let f := fun n y => if p n y ∈ F.image (p n) then 0
      else distinct (pushMeasure T (p n)) k (insert (p n y) (F.image (p n)))
    let g := fun y => if y ∈ F then 0 else distinct T k (insert y F)
    change ∃ m, ∀ n ≥ m, T (f n) = T g
    apply settle
    intro y
    obtain ⟨a, ha⟩ := image_eventually p sep F y
    obtain ⟨b, hb⟩ := ih (insert y F)
    refine ⟨max a b, fun n hn => ?_⟩
    have ⟨h1, h2⟩ := max_le_iff.mp hn
    have z := hb n h2
    rw [Finset.image_insert] at z
    simp only [f, g, ha n h1, z]

theorem limit_support_iff (sep : Resolves p) (k : ℕ) :
    (∃ s : Finset Y, s.card ≤ k ∧ Supported T s) ↔
    ∀ m, ∃ n ≥ m, distinct (pushMeasure T (p n)) (k+1) ∅ = 0 := by
  obtain ⟨a, ha⟩ := distinct_limit T p sep (k+1) ∅
  simp only [Finset.image_empty] at ha
  have c := criterion T k ∅
  simp only [Finset.union_empty] at c
  rw [← c]
  constructor
  · intro h m
    exact ⟨max a m, le_max_right _ _, (ha _ (le_max_left _ _)).trans h⟩
  · intro h
    obtain ⟨n, hn, z⟩ := h a
    exact (ha n hn).symm.trans z

end Collision
#print axioms Collision.settle
#print axioms Collision.image_eventually
#print axioms Collision.distinct_limit
#print axioms Collision.limit_support_iff
