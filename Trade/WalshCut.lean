import Trade.WalshBasic

/-! A signed hyperplane mask. The zero side is specified by the sign a. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh
variable {V : Type} [AddCommGroup V] [Module F V]

def mask (f : V → ℚ) (p : Module.Dual F V) (a : ℚ) (x : V) :=
  if chi p x = a then 0 else f x

theorem signed_chi (p : Module.Dual F V) (x : V) :
    chi p x = 1 ∨ chi p x = -1 := by
  unfold chi
  split <;> simp

theorem mask_eq (f : V → ℚ) (p : Module.Dual F V) {a : ℚ} (ha : |a| = 1) (x : V) :
    2 * mask f p a x = f x - a * (f x * chi p x) := by
  rcases abs_eq (by decide : (0:ℚ) ≤ 1) |>.mp ha with rfl | rfl <;>
    rcases signed_chi p x with e|e <;> norm_num [mask, e] <;> ring

theorem mask_side {f : V → ℚ} {p : Module.Dual F V} {a : ℚ} (ha : |a| = 1)
    (x : V) (hx : mask f p a x ≠ 0) : chi p x = -a := by
  rcases abs_eq (by decide : (0:ℚ) ≤ 1) |>.mp ha with rfl | rfl <;>
    rcases signed_chi p x with e|e <;> simp_all [mask]

theorem mask_abs (f : V → ℚ) (p : Module.Dual F V) (a : ℚ) :
    (fun x => |mask f p a x|) = mask (fun x => |f x|) p a := by
  funext x
  unfold mask
  split <;> simp

variable [Fintype V]
theorem W_mask (f : V → ℚ) (p : Module.Dual F V) {a : ℚ} (ha : |a| = 1)
    (s : Module.Dual F V) :
    2 * W (mask f p a) s = W f s - a * W f (s+p) := by
  simp only [W, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, mask_eq _ _ ha, chi_add]
  ring

theorem W_zero (f : V → ℚ) : W f 0 = ∑ x, f x := by
  simp [W, chi]

theorem mass_mask (f : V → ℚ) (p : Module.Dual F V) {a : ℚ} (ha : |a| = 1) :
    2 * mass (mask f p a) = mass f - a * W (fun x => |f x|) p := by
  have h := W_mask (fun x => |f x|) p ha 0
  rw [← mask_abs, W_zero, W_zero, zero_add] at h
  exact h

theorem cut_grid (f : V → ℚ) (p : Module.Dual F V) {a c : ℚ} (ha : |a| = 1)
    (grid : Grid f c) : Grid (mask f p a) (c/2) := by
  intro s
  obtain ⟨i,hi⟩ := grid s
  obtain ⟨j,hj⟩ := grid (s+p)
  have e := W_mask f p ha s
  rw [hi,hj] at e
  rcases (abs_eq (by decide : (0:ℚ) ≤ 1)).mp ha with h|h
  · refine ⟨i-j, ?_⟩
    rw [h] at e ⊢
    push_cast
    linarith
  · refine ⟨i+j, ?_⟩
    rw [h] at e ⊢
    push_cast
    linarith

theorem double_grid (h : V → ℚ) {c : ℚ} (g : Grid h (c/2)) :
    Grid (fun x => 2 * h x) c := by
  intro p
  obtain ⟨z,hz⟩ := g p
  refine ⟨z, ?_⟩
  have w : W (fun x => 2 * h x) p = 2 * W h p := by
    simp [W, Finset.mul_sum, mul_assoc]
  rw [w,hz]
  ring

omit [AddCommGroup V] [Module F V] in
theorem double_mass (h : V → ℚ) : mass (fun x => 2 * h x) = 2 * mass h := by
  simp [mass, abs_mul, Finset.mul_sum]

theorem unit_spectrum {f : V → ℚ} (g : Grid f 1) (lt : mass f < 2)
    (p : Module.Dual F V) (hp : W f p ≠ 0) : |W f p| = 1 := by
  obtain ⟨z,hz⟩ := g p
  rw [one_mul] at hz
  have h := (abs_W_le_mass f p).trans_lt lt
  rw [hz] at h hp ⊢
  have a : |z| < 2 := by exact_mod_cast h
  have b : z ≠ 0 := by exact_mod_cast hp
  have g0 := abs_pos.mpr b
  have c : |z| = 1 := by omega
  exact_mod_cast c

variable [Fintype (Module.Dual F V)]

theorem spectrum_nonempty (f : V → ℚ) (ne : f ≠ 0) : ∃ p, W f p ≠ 0 := by
  by_contra! bad
  apply ne
  funext x
  have h := inverse f x
  have card : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [bad, card, eq_comm] using h

theorem grid_floor {f : V → ℚ} {c : ℚ} (hc : 0 < c) (g : Grid f c)
    (hne : f ≠ 0) : c ≤ mass f := by
  obtain ⟨p,hp⟩ := spectrum_nonempty f hne
  obtain ⟨z,hz⟩ := g p
  have ne : z ≠ 0 := by
    rintro rfl
    simp [hz] at hp
  have g0 := abs_pos.mpr ne
  have low : (1:ℚ) ≤ |(z:ℚ)| := by exact_mod_cast (show 1 ≤ |z| by omega)
  apply le_trans _ (abs_W_le_mass f p)
  rw [hz, abs_mul, abs_of_pos hc]
  exact le_mul_of_one_le_right hc.le low

end BinaryWalsh
#print axioms BinaryWalsh.mask
#print axioms BinaryWalsh.signed_chi
#print axioms BinaryWalsh.mask_eq
#print axioms BinaryWalsh.mask_side
#print axioms BinaryWalsh.mask_abs
#print axioms BinaryWalsh.W_mask
#print axioms BinaryWalsh.W_zero
#print axioms BinaryWalsh.mass_mask
#print axioms BinaryWalsh.cut_grid
#print axioms BinaryWalsh.double_grid
#print axioms BinaryWalsh.double_mass
#print axioms BinaryWalsh.unit_spectrum
#print axioms BinaryWalsh.spectrum_nonempty
#print axioms BinaryWalsh.grid_floor
