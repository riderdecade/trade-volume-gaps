import Trade.SparsityBase

noncomputable section
open scoped Classical
namespace Collision
open NatOps

variable {I Y : Type*}
variable {T U : (Y → ℕ) →+ ℕ} {s t : Finset Y}

theorem discrepancy (hs : Supported T s) (ht : Supported U t) (ne : T ≠ U) :
    ∃ y, T (delta y) ≠ U (delta y) := by
  by_contra! same
  have a : Supported T (s ∪ t) := by
    apply kill T hs
    exact fun y hy => by simp [miss, hy]
  have b : Supported U (s ∪ t) := by
    apply kill U ht
    exact fun y hy => by simp [miss, hy]
  apply ne
  apply AddMonoidHom.ext
  intro g
  rw [expand T a g, expand U b g]
  exact Finset.sum_congr rfl fun y _ => by rw [same]

theorem two_discrepancies (hs : Supported T s) (ht : Supported U t)
    (ne : T ≠ U) (same : T 1 = U 1) :
    ∃ y z, y ≠ z ∧ T (delta y) ≠ U (delta y) ∧ T (delta z) ≠ U (delta z) := by
  obtain ⟨y, hy⟩ := discrepancy hs ht ne
  suffices ∃ z, y ≠ z ∧ T (delta z) ≠ U (delta z) by
    obtain ⟨z, e, hz⟩ := this
    exact ⟨y, z, e, hy, hz⟩
  by_contra! no
  have a : Supported T (s ∪ t) := by
    apply kill T hs
    exact fun x hx => by simp [miss, hx]
  have b : Supported U (s ∪ t) := by
    apply kill U ht
    exact fun x hx => by simp [miss, hx]
  have eq : T (miss {y}) = U (miss {y}) := by
    rw [expand T a, expand U b]
    apply Finset.sum_congr rfl
    intro z _
    by_cases e : y = z
    · subst z; simp [miss]
    · rw [no z e]
  have one : (1 : Y → ℕ) = delta y + miss {y} := by
    funext z
    by_cases e : z = y <;> simp [delta, miss, e]
  rw [one, map_add, map_add, eq] at same
  exact hy (Nat.add_right_cancel same)

def branch (T : (Y → ℕ) →+ ℕ) (u : Y → Bool) (b : Bool) : (Y → ℕ) →+ ℕ where
  toFun g := T (fun y => if u y = b then g y else 0)
  map_zero' := by simp; exact map_zero T
  map_add' f g := by
    rw [← map_add]
    apply congrArg T
    funext y
    by_cases e : u y = b <;> simp [e]

theorem branch_diff {u : Y → Bool} {y : Y} (d : T (delta y) ≠ U (delta y)) :
    branch T u (u y) ≠ branch U u (u y) := by
  have eq : (fun z => if u z = u y then delta y z else 0) = delta y := by
    funext z
    by_cases h : z = y <;> simp [delta, h]
  intro e
  have v := congrArg (fun M : (Y → ℕ) →+ ℕ => M (delta y)) e
  change T _ = U _ at v
  exact d (by simpa only [eq] using v)

theorem branch_support (h : Supported T s) (u : Y → Bool) (b : Bool) :
    Supported (branch T u b) (s.filter (fun y => u y = b)) := by
  change T _ = 0
  apply kill T h
  intro y hy
  by_cases e : u y = b <;> simp [miss, e, hy]

variable (q : I → Y → Bool)

theorem branch_agrees {k : ℕ} (h : Agrees q T U (k+1)) (i : I) (b : Bool) :
    Agrees q (branch T (q i) b) (branch U (q i) b) k :=
  fun w hw => h ((i,b) :: w) (Nat.succ_le_succ hw)

/-- Every side of a nontrivial ambiguity requires exponentially many distinct atoms. -/
theorem ambiguity (sep : Separates q) (hs : Supported T s) (ht : Supported U t)
    (ne : T ≠ U) {k : ℕ} (a : Agrees q T U k) : 2^k ≤ s.card := by
  induction k generalizing T U s t with
  | zero =>
    rw [pow_zero]
    by_contra bad
    have z : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    have tzero : T 1 = 0 := by
      rw [show (1 : Y → ℕ) = miss ∅ by funext y; simp [miss]]
      exact hs
    have uzero : Supported U ∅ := by
      have u : U 1 = 0 := (total q a).symm.trans tzero
      unfold Supported
      rw [show miss (∅ : Finset Y) = 1 by funext y; simp [miss]]
      exact u
    apply ne
    apply AddMonoidHom.ext
    intro g
    rw [kill T hs g (by simp), kill U uzero g (by simp)]
  | succ k ih =>
    obtain ⟨y, z, yz, dy, dz⟩ := two_discrepancies hs ht ne (total q a)
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, q i y = q i z from fun h => yz (sep y z h))
    have h1 := ih (branch_support hs (q i) (q i y)) (branch_support ht (q i) (q i y))
      (branch_diff dy) (branch_agrees q a i (q i y))
    have h2 := ih (branch_support hs (q i) (q i z)) (branch_support ht (q i) (q i z))
      (branch_diff dz) (branch_agrees q a i (q i z))
    let A := s.filter (fun x => q i x = q i y)
    let D := s.filter (fun x => q i x = q i z)
    have disj : Disjoint A D := by
      apply Finset.disjoint_left.mpr
      exact fun _ ha hd => hi ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hd).2)
    have sub : A ∪ D ⊆ s := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have le := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint disj] at le
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add h1 h2).trans le

theorem sparse_iff (sep : Separates q) (hs : Supported T s) (ht : Supported U t)
    {k : ℕ} (small : s.card < 2^k) : Agrees q T U k ↔ T = U := by
  refine ⟨fun h => ?_, by rintro rfl _ _; rfl⟩
  by_contra ne
  exact (Nat.not_le.mpr small) (ambiguity q sep hs ht ne h)

theorem collision_iff (sep : Separates q) (ht : Supported U t)
    (k : ℕ) (small : distinct T (2^k) ∅ = 0) : Agrees q T U k ↔ T = U := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  rw [← Nat.sub_add_cancel pos, criterion] at small
  obtain ⟨s, size, h⟩ := small
  rw [Finset.union_empty] at h
  exact sparse_iff q sep h ht (by omega)

end Collision
#print axioms Collision.discrepancy
#print axioms Collision.two_discrepancies
#print axioms Collision.branch_diff
#print axioms Collision.branch_support
#print axioms Collision.branch_agrees
#print axioms Collision.ambiguity
#print axioms Collision.sparse_iff
#print axioms Collision.collision_iff
