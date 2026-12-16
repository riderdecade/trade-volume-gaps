import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

noncomputable section
open scoped Classical

namespace IntervalCost

variable {B : Type*} [Preorder B]

def Step (E : B → B → Prop) (s t a b : B) : Prop :=
  (s ≤ a ∧ a ≤ t) ∧ (s ≤ b ∧ b ≤ t) ∧ ((a ≤ b ∧ E a b) ∨ (b ≤ a ∧ E b a))

def StepCost (E : B → B → Prop) (w : B → B → ℕ) (s t a b : B) (n : ℕ) : Prop :=
  (s ≤ a ∧ a ≤ b ∧ b ≤ t ∧ E a b ∧ n = w a b) ∨
  (s ≤ b ∧ b ≤ a ∧ a ≤ t ∧ E b a ∧ n = w b a)

variable (E : B → B → Prop) (w : B → B → ℕ) (s t : B)

theorem step_iff_cost (a b : B) : Step E s t a b ↔ ∃ n, StepCost E w s t a b n := by
  constructor
  · rintro ⟨⟨sa, at'⟩, ⟨sb, bt⟩, ⟨ab, ea⟩ | ⟨ba, eb⟩⟩
    · exact ⟨w a b, Or.inl ⟨sa, ab, bt, ea, rfl⟩⟩
    · exact ⟨w b a, Or.inr ⟨sb, ba, at', eb, rfl⟩⟩
  · rintro ⟨_, ⟨sa, ab, bt, ea, _⟩ | ⟨sb, ba, at', eb, _⟩⟩
    · exact ⟨⟨sa, ab.trans bt⟩, ⟨sa.trans ab, bt⟩, Or.inl ⟨ab, ea⟩⟩
    · exact ⟨⟨sb.trans ba, at'⟩, ⟨sb, ba.trans at'⟩, Or.inr ⟨ba, eb⟩⟩

theorem stepCost_symm {a b : B} {n : ℕ} (h : StepCost E w s t a b n) :
    StepCost E w s t b a n :=
  h.elim Or.inr Or.inl

/-- A walk whose index is its total cost. -/
inductive Walk : B → B → ℕ → Prop
  | nil (a : B) : Walk a a 0
  | tail {a b c : B} {n k : ℕ} : Walk a b n → StepCost E w s t b c k → Walk a c (n + k)

theorem walk_iff_reach (a b : B) :
    (∃ n, Walk E w s t a b n) ↔ Relation.ReflTransGen (Step E s t) a b := by
  constructor
  · rintro ⟨n, hw⟩
    induction hw with
    | nil => exact .refl
    | tail _ he ih => exact ih.tail ((step_iff_cost E w s t _ _).mpr ⟨_, he⟩)
  · intro h
    induction h with
    | refl => exact ⟨0, .nil a⟩
    | tail _ he ih =>
      obtain ⟨n, h⟩ := ih
      obtain ⟨k, hk⟩ := (step_iff_cost E w s t _ _).mp he
      exact ⟨n + k, h.tail hk⟩

def Potential (F : B → ℕ) : Prop :=
  ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → E u v → Nat.dist (F u) (F v) ≤ w u v

theorem walk_dist {F : B → ℕ} (h : Potential E w s t F) {a b : B} {n : ℕ}
    (path : Walk E w s t a b n) : Nat.dist (F a) (F b) ≤ n := by
  induction path with
  | nil => simp [Nat.dist_self]
  | @tail b c n k _ he ih =>
    have localBound : Nat.dist (F b) (F c) ≤ k := by
      rcases he with ⟨sb, bc, ct, e, rfl⟩ | ⟨sc, cb, bt, e, rfl⟩
      · exact h sb bc ct e
      · rw [Nat.dist_comm]
        exact h sc cb bt e
    exact (Nat.dist.triangle_inequality (F a) (F b) (F c)).trans (Nat.add_le_add ih localBound)

private def paid (C : ℕ) (a b : B) (n : ℕ) : Prop :=
  C ≤ n ∨ ∃ q ≤ n, Walk E w s t a b q

private theorem paid_exists (C : ℕ) (a b : B) : ∃ n, paid E w s t C a b n :=
  ⟨C, Or.inl le_rfl⟩

/-- The shortest cost from a to b, capped at C also for inaccessible b. -/
def price (C : ℕ) (a b : B) : ℕ :=
  Nat.find (paid_exists E w s t C a b)

theorem price_le_iff (C : ℕ) (a b : B) (n : ℕ) :
    price E w s t C a b ≤ n ↔ C ≤ n ∨ ∃ q ≤ n, Walk E w s t a b q := by
  constructor
  · intro hb
    rcases Nat.find_spec (paid_exists E w s t C a b) with hc | ⟨q, hq, walk⟩
    · exact Or.inl (hc.trans hb)
    · exact Or.inr ⟨q, hq.trans hb, walk⟩
  · intro hb
    exact Nat.find_min' (paid_exists E w s t C a b) hb

theorem price_anchor (C : ℕ) (a : B) : price E w s t C a a = 0 :=
  Nat.eq_zero_of_le_zero ((price_le_iff E w s t C a a 0).mpr (Or.inr ⟨0, le_rfl, .nil a⟩))

theorem price_step (C : ℕ) (a : B) {u v : B} {k : ℕ}
    (h : StepCost E w s t u v k) : price E w s t C a v ≤ price E w s t C a u + k := by
  apply (price_le_iff E w s t C a v _).mpr
  rcases (price_le_iff E w s t C a u _).mp le_rfl with hc | ⟨q, hq, path⟩
  · exact Or.inl (hc.trans (Nat.le_add_right _ _))
  · exact Or.inr ⟨q + k, Nat.add_le_add_right hq k, path.tail h⟩

theorem price_potential (C : ℕ) (a : B) : Potential E w s t (price E w s t C a) := by
  intro u v su uv vt e
  have h : StepCost E w s t u v (w u v) := Or.inl ⟨su, uv, vt, e, rfl⟩
  have f := price_step E w s t C a h
  have b := price_step E w s t C a (stepCost_symm E w s t h)
  unfold Nat.dist
  omega

theorem bounded_iff_between (a b : B) (K : ℕ) :
    (∃ n ≤ K, Walk E w s t a b n) ↔
      ∀ F : B → ℕ, Potential E w s t F → Nat.dist (F a) (F b) ≤ K := by
  constructor
  · rintro ⟨n, hn, path⟩ F hF
    exact (walk_dist E w s t hF path).trans hn
  · intro h
    have hb := h (price E w s t (K + 1) a) (price_potential E w s t (K + 1) a)
    rw [price_anchor, Nat.dist_zero_left] at hb
    exact ((price_le_iff E w s t (K + 1) a b K).mp hb).resolve_left
      (Nat.not_succ_le_self K)

theorem bounded_iff (K : ℕ) :
    (∃ n ≤ K, Walk E w s t s t n) ↔
      ∀ F : B → ℕ, Potential E w s t F → Nat.dist (F s) (F t) ≤ K :=
  bounded_iff_between E w s t s t K

end IntervalCost

#print axioms IntervalCost.step_iff_cost
#print axioms IntervalCost.stepCost_symm
#print axioms IntervalCost.walk_iff_reach
#print axioms IntervalCost.walk_dist
#print axioms IntervalCost.price_le_iff
#print axioms IntervalCost.price_anchor
#print axioms IntervalCost.price_step
#print axioms IntervalCost.price_potential
#print axioms IntervalCost.bounded_iff_between
#print axioms IntervalCost.bounded_iff
