import Trade.Collision

/-! Positive point weights form the unique least support of a finitely supported additive probe. -/

noncomputable section
open scoped Classical

namespace Collision

open NatOps

variable {Y : Type*} (T : (Y → ℕ) →+ ℕ)

/-- Remove the zero-weight points from a candidate support. -/
def positiveSupport (s : Finset Y) : Finset Y :=
  s.filter fun y => 0 < T (delta y)

theorem weight_zero_outside {s : Finset Y} (hs : Supported T s) {y : Y} (hy : y ∉ s) :
    T (delta y) = 0 := by
  apply kill T hs
  intro z hz
  have hzy : z ≠ y := fun e => hy (e ▸ hz)
  simp [delta, hzy]

theorem mem_positiveSupport {s : Finset Y} (hs : Supported T s) (y : Y) :
    y ∈ positiveSupport T s ↔ 0 < T (delta y) := by
  rw [positiveSupport, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra hy
  exact (Nat.ne_of_gt h) (weight_zero_outside T hs hy)

theorem positiveSupport_expand {s : Finset Y} (hs : Supported T s) (g : Y → ℕ) :
    T g = ∑ y ∈ positiveSupport T s, g y * T (delta y) := by
  rw [expand T hs g, positiveSupport, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : 0 < T (delta y)
  · simp [h]
  · have hz : T (delta y) = 0 := Nat.eq_zero_of_not_pos h
    simp [hz]

theorem supported_iff_positiveSupport_subset {s : Finset Y} (hs : Supported T s)
    (u : Finset Y) : Supported T u ↔ positiveSupport T s ⊆ u := by
  constructor
  · intro hu y hy
    by_contra h
    exact (Nat.ne_of_gt ((mem_positiveSupport T hs y).mp hy)) (weight_zero_outside T hu h)
  · intro hu
    unfold Supported
    rw [positiveSupport_expand T hs]
    refine Finset.sum_eq_zero fun y hy => ?_
    simp [miss, hu hy]

theorem positiveSupport_supported {s : Finset Y} (hs : Supported T s) :
    Supported T (positiveSupport T s) :=
  (supported_iff_positiveSupport_subset T hs _).mpr (fun _ h => h)

theorem positiveSupport_independent {s u : Finset Y} (hs : Supported T s) (hu : Supported T u) :
    positiveSupport T s = positiveSupport T u := by
  ext y
  rw [mem_positiveSupport T hs y, mem_positiveSupport T hu y]

theorem positiveSupport_card_le {s : Finset Y} (hs : Supported T s) :
    (positiveSupport T s).card ≤ T 1 := by
  rw [positiveSupport_expand T hs 1]
  simpa only [Pi.one_apply, one_mul, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using
    (Finset.sum_le_sum (s := positiveSupport T s)
      (fun y hy => (mem_positiveSupport T hs y).mp hy) :
      (∑ _y ∈ positiveSupport T s, 1) ≤ ∑ y ∈ positiveSupport T s, T (delta y))

/-- The least cutoff is the cardinality of the unique least support. -/
theorem distinct_iff_positiveSupport_card_le {s : Finset Y} (hs : Supported T s) (k : ℕ) :
    distinct T (k + 1) ∅ = 0 ↔ (positiveSupport T s).card ≤ k := by
  rw [criterion]
  simp only [Finset.union_empty]
  constructor
  · rintro ⟨u, hu, h⟩
    exact (Finset.card_le_card ((supported_iff_positiveSupport_subset T hs u).mp h)).trans hu
  · intro h
    exact ⟨positiveSupport T s, h, positiveSupport_supported T hs⟩

theorem finite_mass [Finite Y] : distinct T (T 1 + 1) ∅ = 0 := by
  let _ := Fintype.ofFinite Y
  have hs : Supported T Finset.univ := by
    have h : miss (Finset.univ : Finset Y) = 0 := by
      funext y
      simp [miss]
    change T (miss (Finset.univ : Finset Y)) = 0
    rw [h, map_zero]
  exact (distinct_iff_positiveSupport_card_le T hs _).mpr (positiveSupport_card_le T hs)

variable {Z : Type*}

/-- Push a probe forward by precomposing its queries with the observation map. -/
def pushMeasure (f : Y → Z) : (Z → ℕ) →+ ℕ :=
  T.comp (NatOps.pull f).act

theorem pushMeasure_supported {s : Finset Y} (hs : Supported T s) (f : Y → Z) :
    Supported (pushMeasure T f) ((positiveSupport T s).image f) := by
  change T (miss ((positiveSupport T s).image f) ∘ f) = 0
  apply kill T (positiveSupport_supported T hs)
  intro y hy
  simp [miss, Finset.mem_image_of_mem f hy]

theorem positiveSupport_pushMeasure {s : Finset Y} (hs : Supported T s) (f : Y → Z) :
    positiveSupport (pushMeasure T f) ((positiveSupport T s).image f) =
      (positiveSupport T s).image f := by
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  apply (mem_positiveSupport (pushMeasure T f) (pushMeasure_supported T hs f) _).mpr
  apply lt_of_lt_of_le ((mem_positiveSupport T hs y).mp hy)
  change T (delta y) ≤ T (delta (f y) ∘ f)
  apply monotone
  intro x
  by_cases h : x = y
  · simp [delta, h]
  · simp [delta, h]

theorem positiveSupport_pushMeasure_card_le {s : Finset Y} (hs : Supported T s) (f : Y → Z) :
    (positiveSupport (pushMeasure T f) ((positiveSupport T s).image f)).card ≤
      (positiveSupport T s).card := by
  rw [positiveSupport_pushMeasure T hs]
  exact Finset.card_image_le

end Collision

#print axioms Collision.positiveSupport
#print axioms Collision.weight_zero_outside
#print axioms Collision.mem_positiveSupport
#print axioms Collision.positiveSupport_expand
#print axioms Collision.supported_iff_positiveSupport_subset
#print axioms Collision.positiveSupport_supported
#print axioms Collision.positiveSupport_independent
#print axioms Collision.positiveSupport_card_le
#print axioms Collision.distinct_iff_positiveSupport_card_le
#print axioms Collision.finite_mass
#print axioms Collision.pushMeasure
#print axioms Collision.pushMeasure_supported
#print axioms Collision.positiveSupport_pushMeasure
#print axioms Collision.positiveSupport_pushMeasure_card_le
