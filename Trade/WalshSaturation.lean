import Trade.WalshBasic

/-! Equality at the integral spectral bound. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem saturated_match (h : V → ℚ) (p : Module.Dual F V) (hp : |W h p| = mass h) (x : V) :
    h x * W h p * chi p x = |h x| * mass h := by
  have hle : ∀ y ∈ Finset.univ, h y * W h p * chi p y ≤ |h y| * mass h := by
    intro y _
    exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_chi, mul_one, hp])
  have he : (∑ y, h y * W h p * chi p y) = ∑ y, |h y| * mass h := by
    calc
      _ = W h p * W h p := by
        conv_rhs => lhs; unfold W
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
        rw [← abs_mul_abs_self, hp, ← Finset.sum_mul]
        rfl
  exact (Finset.sum_eq_sum_iff_of_le hle).mp he x (Finset.mem_univ x)

theorem grid_saturated (h : V → ℚ) {c : ℚ} (hc : 0 < c) (hm : mass h = c)
    (hg : Grid h c) {p : Module.Dual F V} (hp : W h p ≠ 0) : |W h p| = mass h := by
  obtain ⟨z, hz⟩ := hg p
  have hn : z ≠ 0 := fun he => hp (by simp [hz, he])
  have hz' : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hn
  refine le_antisymm (abs_W_le_mass h p) ?_
  rw [hm, hz, abs_mul, abs_of_pos hc]
  simpa using mul_le_mul_of_nonneg_left hz' hc.le

/-- Every frequency in the support contributes the same summand to inversion. -/
def Aligned (h : V → ℚ) (x : V) : Prop :=
  ∀ p q, W h p ≠ 0 → W h q ≠ 0 → W h p * chi p x = W h q * chi q x

theorem aligned_on_support (h : V → ℚ) {c : ℚ} (hc : 0 < c) (hm : mass h = c)
    (hg : Grid h c) {x : V} (hx : h x ≠ 0) : Aligned h x := by
  intro p q hp hq
  apply mul_left_cancel₀ hx
  rw [← mul_assoc, ← mul_assoc, saturated_match h p (grid_saturated h hc hm hg hp),
    saturated_match h q (grid_saturated h hc hm hg hq)]

/-- The common kernel of the differences between supported frequencies and q. -/
def alignmentSpace (h : V → ℚ) (q : Module.Dual F V) : Submodule F V where
  carrier := {v | ∀ p, W h p ≠ 0 → p v = q v}
  zero_mem' := by intro p _; simp
  add_mem' := by
    intro v w hv hw p hp
    rw [map_add, map_add, hv p hp, hw p hp]
  smul_mem' := by
    intro a v hv p hp
    rw [map_smul, map_smul, hv p hp]

theorem aligned_diff (h : V → ℚ) {q : Module.Dual F V} (hq : W h q ≠ 0)
    {x y : V} (hx : Aligned h x) (hy : Aligned h y) :
    x + y ∈ alignmentSpace h q := by
  intro p hp
  have e : chi p (x + y) = chi q (x + y) := by
    apply mul_left_cancel₀ (mul_ne_zero hq (show chi q x ≠ 0 from
      abs_ne_zero.mp (by rw [abs_chi]; exact one_ne_zero)))
    rw [← hx p q hp hq, chi_add_right, chi_add_right]
    calc
      _ = W h p * chi p y := by rw [mul_assoc, ← mul_assoc (chi p x), chi_sq, one_mul]
      _ = _ := by
        rw [hy p q hp hq, hx p q hp hq, mul_assoc, ← mul_assoc (chi q x), chi_sq, one_mul]
  rcases bit (p (x + y)) with hp' | hp' <;> rcases bit (q (x + y)) with hq' | hq' <;>
    simp [chi, hp', hq'] at e ⊢ <;> norm_num at e

variable [Fintype (Module.Dual F V)]

theorem abs_shift (h : V → ℚ) {q : Module.Dual F V} {v : V}
    (hv : v ∈ alignmentSpace h q) (x : V) : |h (x + v)| = |h x| := by
  have he : h (x + v) = h x * chi q v := by
    apply mul_left_cancel₀ (show (Fintype.card V : ℚ) ≠ 0 from
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [← mul_assoc, ← inverse, ← inverse, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hz : W h p = 0
    · simp [hz]
    have hp : chi p v = chi q v := by simp [chi, hv p hz]
    rw [chi_add_right, hp, mul_assoc]
  rw [he, abs_mul, abs_chi, mul_one]

theorem exists_frequency (h : V → ℚ) (hm : mass h ≠ 0) : ∃ q, W h q ≠ 0 := by
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hn : (∑ p, W h p * chi p x) ≠ 0 := by
    rw [inverse]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (abs_ne_zero.mp hx)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨q, left_ne_zero_of_mul hq⟩

theorem saturation (h : V → ℚ) {c : ℚ} (hc : 0 < c) (hm : mass h = c)
    (hg : Grid h c) (x : V) : h x ≠ 0 ↔ Aligned h x := by
  refine ⟨aligned_on_support h hc hm hg, fun hx => ?_⟩
  have hn : mass h ≠ 0 := hm.symm ▸ hc.ne'
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨q, hq⟩ := exists_frequency h hn
  have e := abs_shift h (aligned_diff h hq (aligned_on_support h hc hm hg (abs_ne_zero.mp hy)) hx) y
  rw [← add_assoc, add_self, zero_add] at e
  exact abs_ne_zero.mp (e.symm ▸ hy)

theorem grid_abs (h : V → ℚ) {c : ℚ} (hc : 0 < c) (hm : mass h = c)
    (hg : Grid h c) : Grid (fun x => |h x|) c := by
  obtain ⟨q, hq⟩ := exists_frequency h (hm.symm ▸ hc.ne')
  obtain ⟨z, hz⟩ := hg q
  have he (x : V) : |h x| = h x * chi q x * z := by
    apply mul_right_cancel₀ hc.ne'
    rw [← hm, ← saturated_match h q (grid_saturated h hc hm hg hq), hz, hm]
    ring
  intro p
  obtain ⟨w, hw⟩ := hg (p + q)
  refine ⟨w * z, ?_⟩
  rw [← W_mul_chi] at hw
  rw [Int.cast_mul, ← mul_assoc, ← hw]
  unfold W
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp only [he]; ring

/-- The support is the translate of a linear subspace through each of its points. -/
theorem support_coset (h : V → ℚ) {c : ℚ} (hc : 0 < c) (hm : mass h = c)
    (hg : Grid h c) {q : Module.Dual F V} (hq : W h q ≠ 0) {x : V} (hx : h x ≠ 0)
    (v : V) : h (x + v) ≠ 0 ↔ v ∈ alignmentSpace h q := by
  constructor
  · intro hv
    have e := aligned_diff h hq (aligned_on_support h hc hm hg hx)
      (aligned_on_support h hc hm hg hv)
    rwa [← add_assoc, add_self, zero_add] at e
  intro hv
  rw [← abs_ne_zero, abs_shift h hv x]
  exact abs_ne_zero.mpr hx

theorem minimal_integral (h : V → ℚ) {c : ℚ} (hc : 0 < c) (hm : mass h = c)
    (hg : Grid h c) : ∃ a : ℕ, ∀ x, h x ≠ 0 → |h x| = c / 2 ^ a := by
  obtain ⟨q, hq⟩ := exists_frequency h (hm.symm ▸ hc.ne')
  let H := alignmentSpace h q
  refine ⟨Module.finrank F H, ?_⟩
  intro x hx
  have hz : (∑ y : {v : V // v ∉ H}, |h (x + (y : V))|) = 0 := by
    refine Finset.sum_eq_zero fun y _ => abs_eq_zero.mpr ?_
    by_contra hn
    exact y.property ((support_coset h hc hm hg hq hx y).mp hn)
  have hs := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ H) (fun v => |h (x + v)|)
  rw [hz, add_zero] at hs
  have he : (∑ _ : H, |h x|) = c := by
    calc
      _ = ∑ y : H, |h (x + (y : V))| :=
        Finset.sum_congr rfl fun y _ => (abs_shift h (q := q) y.property x).symm
      _ = _ := hs.trans ((Equiv.sum_comp (Equiv.addLeft x) (fun y => |h y|)).trans hm)
  rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)), mul_comm]
  simpa [card_eq_pow H] using he

end BinaryWalsh
#print axioms BinaryWalsh.saturated_match
#print axioms BinaryWalsh.grid_saturated
#print axioms BinaryWalsh.aligned_on_support
#print axioms BinaryWalsh.aligned_diff
#print axioms BinaryWalsh.abs_shift
#print axioms BinaryWalsh.exists_frequency
#print axioms BinaryWalsh.saturation
#print axioms BinaryWalsh.grid_abs
#print axioms BinaryWalsh.support_coset
#print axioms BinaryWalsh.minimal_integral
