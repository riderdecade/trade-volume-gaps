import Trade.AuditError

noncomputable section
namespace AuditError

open Witness IntervalCost
open scoped Classical
variable {B : Type} [Preorder B] (E : B → B → Prop) (w : B → B → ℕ)
variable (s t : B) (K : ℕ)

def origin (t : B) : Chart.{0,0} B where
  Obj i := PLift (i ≤ t)
  res h x := ⟨h.trans x.down⟩
  ident _ := Subsingleton.elim _ _
  comp _ _ _ := Subsingleton.elim _ _

def scale (s : B) (K : ℕ) : Chart.{0,0} B where
  Obj i := (s ≤ i) → Fin (K+2)
  res h x p := x (p.trans h)
  ident _ := rfl
  comp _ _ _ := rfl

theorem origin_finite (i : B) : Finite ((origin t).Obj i) := by
  change Finite (PLift (i ≤ t))
  infer_instance

theorem scale_finite (i : B) : Finite ((scale s K).Obj i) := by
  change Finite ((s ≤ i) → Fin (K+2))
  by_cases a : s ≤ i
  · exact Finite.of_injective (fun f : (s ≤ i) → Fin (K+2) => f a)
      (fun _ _ h => funext fun _ => h)
  · have : Subsingleton ((s ≤ i) → Fin (K+2)) := ⟨fun _ _ => funext fun h => (a h).elim⟩
    exact Finite.of_subsingleton

def gauge : Gauge (scale s K) where
  d i x y := if h : s ≤ i then Nat.dist (x h).val (y h).val else 0
  self := by
    intro i x
    split
    · exact Nat.dist_self _
    · rfl
  separate := by
    intro i x y h
    funext a
    rw [dite_eq_left a] at h
    apply Fin.ext
    unfold Nat.dist at h
    omega
  symm := by
    intro i x y
    split
    · exact Nat.dist_comm _ _
    · rfl
  tri := by
    intro i x y z
    split
    · exact Nat.dist.triangle_inequality _ _ _
    · exact Nat.zero_le _
  shrink := by
    intro i j h x y
    by_cases a : s ≤ i
    · rw [dite_eq_left a,dite_eq_left (a.trans h)]
      exact le_rfl
    · rw [dite_eq_right a]
      exact Nat.zero_le _

def cap (i : B) : Fin (K+2) :=
  ⟨price E w s t (K+1) s i, Nat.lt_succ_of_le
    ((price_le_iff E w s t (K+1) s i _).mpr (Or.inl le_rfl))⟩

def extreme (i : B) : (origin t).Obj i → (scale s K).Obj i :=
  fun _ _ => cap E w s t K i

theorem legal : Checks E w (gauge s K) (extreme E w s t K) := by
  intro i j h e x
  by_cases a : s ≤ i
  · simp only [gauge,dite_eq_left a]
    exact price_potential E w s t (K+1) s a h x.down e
  · simp only [gauge,dite_eq_right a, Nat.zero_le]

theorem attained (h : s ≤ t) :
    (gauge s K).d s (extreme E w s t K s ((origin t).res h ⟨le_rfl⟩))
      ((scale s K).res h (extreme E w s t K t ⟨le_rfl⟩)) = price E w s t (K+1) s t := by
  unfold gauge
  simp only [dite_eq_left (le_refl s)]
  change Nat.dist (price E w s t (K+1) s s) (price E w s t (K+1) s t) = _
  rw [price_anchor,Nat.dist_zero_left]

theorem optimal (h : s ≤ t) :
    CanBound E w h K ↔ ∃ n ≤ K, Walk E w s t s t n := by
  refine ⟨?_,of_walk E w h K⟩
  intro all
  let _ := origin_finite t
  let _ := scale_finite s K
  have a := all (origin t) (scale s K) (gauge s K) (extreme E w s t K) (legal E w s t K) ⟨le_rfl⟩
  rw [attained,price_le_iff] at a
  exact a.resolve_left (Nat.not_succ_le_self K)

theorem scalar_iff (h : s ≤ t) :
    CanBound E w h K ↔ ∀ F, Potential E w s t F → Nat.dist (F s) (F t) ≤ K :=
  (optimal E w s t K h).trans (bounded_iff E w s t K)

end AuditError

#print axioms AuditError.origin_finite
#print axioms AuditError.scale_finite
#print axioms AuditError.gauge
#print axioms AuditError.cap
#print axioms AuditError.legal
#print axioms AuditError.attained
#print axioms AuditError.optimal
#print axioms AuditError.scalar_iff
