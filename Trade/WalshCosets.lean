import Trade.WalshBasic

/-! The two halves of the spectrum of a slice meet each relevant coset
equally. Positive corrected coefficients determine the sign on each coset. -/

noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype (Module.Dual F V)]
  (h : V → ℚ)

/-- Characters constant on the support of h. -/
def constantChars : Finset (Module.Dual F V) :=
  Finset.univ.filter fun v => ∃ c : ℚ, ∀ x, h x ≠ 0 → chi v x = c

theorem mem_constantChars (v : Module.Dual F V) :
    v ∈ constantChars h ↔ ∃ c : ℚ, ∀ x, h x ≠ 0 → chi v x = c := by
  simp [constantChars]

theorem constantChars_add {v w : Module.Dual F V}
    (hv : v ∈ constantChars h) (hw : w ∈ constantChars h) : v + w ∈ constantChars h := by
  obtain ⟨a, ha⟩ := (mem_constantChars h v).mp hv
  obtain ⟨b, hb⟩ := (mem_constantChars h w).mp hw
  refine (mem_constantChars h _).mpr ⟨a*b, fun x hx => ?_⟩
  rw [chi_add, ha x hx, hb x hx]

private theorem mem_shift (v : Module.Dual F V) {w : Module.Dual F V}
    (hw : w ∈ constantChars h) : v + w ∈ constantChars h ↔ v ∈ constantChars h := by
  refine ⟨fun e => ?_, fun e => constantChars_add h e hw⟩
  simpa only [add_assoc, add_self, add_zero] using constantChars_add h e hw

omit [Fintype (Module.Dual F V)] in
private theorem mem_translate (S : Finset (Module.Dual F V)) (p d : Module.Dual F V) :
    p ∈ S.image (· + d) ↔ p + d ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [add_assoc, add_self, add_zero]
  · exact fun hp => ⟨p+d, hp, by rw [add_assoc, add_self, add_zero]⟩

variable [Fintype V] (R : Finset (Module.Dual F V))

omit [Fintype (Module.Dual F V)] in
theorem W_shift_constant (r v : Module.Dual F V) {c : ℚ}
    (hc : ∀ x, h x ≠ 0 → chi v x = c) : W h (r+v) = c * W h r := by
  rw [W, W, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : h x = 0
  · simp [hx]
  rw [chi_add, hc x hx]
  ring

/-- Translation by d swaps the two pieces of the spectrum inside the coset of r.
Membership of r already implies a nonzero coefficient. -/
theorem coset_count (d : Module.Dual F V) (hd : d ∈ constantChars h)
    (support : ∀ p, W h p ≠ 0 ↔ p ∈ R ∪ R.image (· + d))
    (split : Disjoint R (R.image (· + d))) {r : Module.Dual F V} (hr : r ∈ R) :
    2 * (R.filter fun s => r + s ∈ constantChars h).card = (constantChars h).card := by
  let L := R.filter fun s => r + s ∈ constantChars h
  have disj : Disjoint L (L.image (· + d)) := by
    refine Finset.disjoint_left.mpr fun p hp hpd => ?_
    exact Finset.disjoint_left.mp split (Finset.mem_filter.mp hp).1
      ((mem_translate R p d).mpr (Finset.mem_filter.mp ((mem_translate L p d).mp hpd)).1)
  have coeff : W h r ≠ 0 := (support r).mpr (Finset.mem_union_left _ hr)
  have partition : L ∪ L.image (· + d) = (constantChars h).image (· + r) := by
    ext p
    simp only [L, Finset.mem_union, mem_translate, Finset.mem_filter]
    rw [add_comm p r, ← add_assoc r p d, mem_shift h _ hd, ← or_and_right,
      ← mem_translate R p d, ← Finset.mem_union, ← support]
    refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨c, hc⟩ := (mem_constantChars h _).mp hp
    have eq := W_shift_constant h p _ hc
    rw [add_comm r p, ← add_assoc, add_self, zero_add] at eq
    intro hz
    exact coeff (by rw [eq, hz, mul_zero])
  have eq := congrArg Finset.card partition
  rw [Finset.card_union_of_disjoint disj,
    Finset.card_image_of_injective _ (fun _ _ => add_right_cancel),
    Finset.card_image_of_injective _ (fun _ _ => add_right_cancel), ← two_mul] at eq
  exact eq

/-- Corrected characters in a common coset agree on every support point.
Their equal, nonzero corrected Walsh coefficients rule out a relative minus sign. -/
theorem corrected_iff (ε : Module.Dual F V → ℚ)
    (signs : ∀ p ∈ R, ε p = 1 ∨ ε p = -1)
    (coeff : ∀ p ∈ R, ε p * W h p = 1/2)
    {r s : Module.Dual F V} (hr : r ∈ R) (hs : s ∈ R) :
    r + s ∈ constantChars h ↔ ∀ x, h x ≠ 0 → ε r * chi r x = ε s * chi s x := by
  rw [mem_constantChars]
  constructor
  · rintro ⟨c, hc⟩ x hx
    have eq := W_shift_constant h r _ hc
    rw [← add_assoc, add_self, zero_add] at eq
    have nz : W h r ≠ 0 := by
      intro hz
      have hw := coeff r hr
      rw [hz, mul_zero] at hw
      exact (div_ne_zero one_ne_zero two_ne_zero) hw.symm
    have factor : ε r = ε s * c := by
      apply mul_right_cancel₀ nz
      rw [mul_assoc, ← eq, coeff r hr, coeff s hs]
    have point : chi s x = c * chi r x := by
      rw [← hc x hx, add_comm r s, chi_add, mul_assoc, chi_sq, mul_one]
    rw [point, ← mul_assoc, ← factor]
  · intro same
    have sq : ε r * ε r = 1 := by
      rcases signs r hr with e | e <;> simp [e]
    refine ⟨ε r * ε s, fun x hx => ?_⟩
    rw [chi_add]
    calc
      _ = ε r * (ε r * chi r x) * chi s x := by rw [← mul_assoc, sq, one_mul]
      _ = ε r * ε s := by rw [same x hx, mul_assoc, mul_assoc, chi_sq, mul_one]

end BinaryWalsh

#print axioms BinaryWalsh.constantChars
#print axioms BinaryWalsh.mem_constantChars
#print axioms BinaryWalsh.constantChars_add
#print axioms BinaryWalsh.W_shift_constant
#print axioms BinaryWalsh.coset_count
#print axioms BinaryWalsh.corrected_iff
