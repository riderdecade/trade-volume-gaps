import Trade.CollisionLimit
import Trade.CollisionDual
import Mathlib.Data.Fintype.Pi

noncomputable section
open scoped Classical
namespace Collision
open NatOps Witness

variable {Y : Type*} {Z : ℕ → Type*} (p : ∀ n, Y → Z n)
variable (T U : (Y → ℕ) →+ ℕ)

theorem has_support (sep : Resolves p) [∀ n, Finite (Z n)] :
    ∃ s : Finset Y, s.card ≤ T 1 ∧ Supported T s := by
  apply (limit_support_iff T p sep (T 1)).mpr
  intro m
  exact ⟨m, le_rfl, finite_mass (pushMeasure T (p m))⟩

/-- The same cofinal subsequence need not be chosen for different input rows. -/
def SameViews := ∀ m, ∃ n ≥ m, pushMeasure T (p n) = pushMeasure U (p n)

theorem transfer (eq : SameViews p T U) (f : ∀ n, Z n → ℕ) (g : Y → ℕ)
    (stable : ∀ y, ∃ b, ∀ n ≥ b, f n (p n y) = g y) : T g = U g := by
  obtain ⟨a, ha⟩ := settle T (fun n => f n ∘ p n) g stable
  obtain ⟨b, hb⟩ := settle U (fun n => f n ∘ p n) g stable
  obtain ⟨n, h, e⟩ := eq (max a b)
  have ⟨al, bl⟩ := max_le_iff.mp h
  rw [← ha n al, ← hb n bl]
  exact congrArg (fun L : (Z n → ℕ) →+ ℕ => L (f n)) e

theorem views_recover (sep : Resolves p) {s : Finset Y} (hs : Supported T s)
    (eq : SameViews p T U) : T = U := by
  have hu : Supported U s := by
    have e := transfer p T U eq (fun n => miss (s.image (p n))) (miss s) (by
      intro y
      obtain ⟨a, ha⟩ := image_eventually p sep s y
      exact ⟨a, fun n h => by simp only [miss, ha n h]⟩)
    exact e.symm.trans hs
  have atom (y : Y) : T (delta y) = U (delta y) := by
    apply transfer p T U eq (fun n => delta (p n y))
    intro z
    by_cases h : z = y
    · exact ⟨0, fun n _ => by simp [h, delta]⟩
    obtain ⟨a, ha⟩ := sep z y h
    exact ⟨a, fun n hn => by simp [delta, h, ha n hn]⟩
  apply AddMonoidHom.ext
  intro f
  rw [expand T hs, expand U hu]
  exact Finset.sum_congr rfl (fun y _ => by rw [atom])

theorem views_iff (sep : Resolves p) [∀ n, Finite (Z n)] : SameViews p T U ↔ T = U := by
  obtain ⟨_, _, h⟩ := has_support p T sep
  exact ⟨views_recover p T U sep h, by rintro rfl m; exact ⟨m, le_rfl, rfl⟩⟩

/-- Countably many finite measurements jointly separate the points.
There is no cardinality restriction on the represented set in the definition. -/
def Presented (Y : Type*) : Prop :=
  ∃ (Z : ℕ → Type) (_ : ∀ n, Finite (Z n)) (p : ∀ n, Y → Z n), Resolves p

theorem prefixes {V : ℕ → Type} [∀ n, Finite (V n)] (obs : ∀ n, Y → V n)
    (sep : ∀ x y, (∀ n, obs n x = obs n y) → x = y) : Presented Y := by
  refine ⟨fun n => (j : Fin n) → V j.val, fun _ => inferInstance,
    fun _ y j => obs j.val y, ?_⟩
  intro x y ne
  have e : ¬ ∀ n, obs n x = obs n y := fun he => ne (sep x y he)
  obtain ⟨m, hm⟩ := not_forall.mp e
  exact ⟨m+1, fun _ hn eq => hm (congrFun eq ⟨m, hn⟩)⟩

theorem presented_pass {X : Type*} (hy : Presented Y) (T : Op X Y) : Pass T := by
  obtain ⟨Z, fin, p, h⟩ := hy
  intro x
  obtain ⟨s, card, hs⟩ := has_support p (row T x) h
  rw [row_one] at card
  exact (criterion _ 1 ∅).mpr ⟨s, card, by rwa [Finset.union_empty]⟩

variable {B : Type} [Preorder B] (P Q : Chart.{0,0} B)

def presentedDual (hy : ∀ i, Presented (Q.Obj i)) :
    Chart.Hom P Q ≃ {T : Family P Q // Commutes T} :=
  (chartDual P Q).trans
    { toFun := fun T => ⟨T.val, T.property.1⟩
      invFun := fun T => ⟨T.val, T.property, fun i => presented_pass (hy i) (T.val i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Collision

#print axioms Collision.has_support
#print axioms Collision.transfer
#print axioms Collision.views_recover
#print axioms Collision.views_iff
#print axioms Collision.prefixes
#print axioms Collision.presented_pass
#print axioms Collision.presentedDual
