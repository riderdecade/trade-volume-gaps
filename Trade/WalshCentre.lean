import Trade.WalshFlat
import Trade.WalshPairs

/-! A single class with an aligned centre. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

namespace Centre

/-- At an aligned point, inversion and Parseval give the same absolute sum. -/
theorem energy (f : V → ℚ) (h : Obstruction f) (x : V) (ha : Aligned f x) :
    (∑ y, f y ^ 2) = |f x| := by
  let _ := finiteDual V
  obtain ⟨q, hq⟩ := exists_frequency f h.pos.ne'
  have he (p : Module.Dual F V) :
      W f p ^ 2 = W f p * chi p x * (W f q * chi q x) := by
    by_cases hp : W f p = 0
    · simp [hp]
    rw [← ha p q hp hq, mul_mul_mul_comm, chi_sq, mul_one, sq]
  have e : (∑ y, f y ^ 2) = f x * (W f q * chi q x) := by
    apply mul_left_cancel₀ (show (Fintype.card V : ℚ) ≠ 0 from
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [← parseval, ← mul_assoc, ← inverse, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => he p
  have hn : 0 ≤ ∑ y, f y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg hn, e, abs_mul, corrected_abs f q (unit_spectrum h.grid h.lt q hq), mul_one]

/-- Off the centre all values belong to c times the integers. Since 1/c is
integral and the total signed sum is integral, the centre belongs to this grid too. -/
theorem integral (f : V → ℚ) (g : Grid f 1) (x : V) (a : ℕ) {c : ℚ}
    (hc : 0 < c) (dc : c = (1 / 2 : ℚ) / 2 ^ a)
    (flat : ∀ y, y ≠ x → f y ≠ 0 → |f y| = c) :
    ∃ b : ℤ, |f x| = c * b := by
  have off (y : V) : ∃ z : ℤ, f y = c * z + if y = x then f x else 0 := by
    by_cases hy : y = x
    · exact ⟨0, by simp [hy]⟩
    by_cases hz : f y = 0
    · exact ⟨0, by simp [hy, hz]⟩
    rcases (abs_eq hc.le).mp (flat y hy hz) with e | e
    · exact ⟨1, by simp [hy, e]⟩
    exact ⟨-1, by simp [hy, e]⟩
  choose z hz using off
  obtain ⟨j, hj⟩ := g 0
  rw [W_zero, one_mul] at hj
  have hsum : (j : ℚ) = c * ↑(∑ y, z y) + f x := by
    calc
      _ = ∑ y, (c * (z y : ℚ) + if y = x then f x else 0) :=
        hj.symm.trans (Finset.sum_congr rfl fun y _ => hz y)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  let k : ℤ := 2 ^ (a + 1)
  have hk : c * k = 1 := by
    rw [dc]
    unfold k
    push_cast
    rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
    norm_num
  let b := j * k - ∑ y, z y
  have hb : f x = c * b := by
    unfold b
    rw [Int.cast_sub, Int.cast_mul, mul_sub, mul_left_comm c (j : ℚ), hk, mul_one]
    linarith
  exact ⟨|b|, by rw [hb, abs_mul, abs_of_pos hc, Int.cast_abs]⟩

/-- If the centre carries at most one half, its multiple of the common
amplitude is either one or two. -/
theorem sparse (f : V → ℚ) (h : Obstruction f) (x : V) (hx : f x ≠ 0)
    (ha : Aligned f x) (a : ℕ) (flat : ∀ y, y ≠ x → f y ≠ 0 →
      |f y| = (1 / 2 : ℚ) / 2 ^ a) (hs : |f x| ≤ 1 / 2) : False := by
  let c := (1 / 2 : ℚ) / 2 ^ a
  have hc : 0 < c := div_pos (by norm_num) (pow_pos (by norm_num) _)
  obtain ⟨b, hb⟩ := integral f h.grid x a hc rfl flat
  have e (y : V) : f y ^ 2 = c * |f y| +
      if y = x then |f x| ^ 2 - c * |f x| else 0 := by
    by_cases hy : y = x
    · subst y
      simp
    by_cases hz : f y = 0
    · simp [hy, hz]
    rw [← sq_abs, flat y hy hz, ite_eq_right hy, add_zero, sq]
  have ep := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => e y)
  rw [energy f h x ha, Finset.sum_add_distrib, ← Finset.mul_sum] at ep
  have ee : |f x| = c * mass f + (|f x| ^ 2 - c * |f x|) := by
    simpa [mass] using ep
  have en : mass f = (b : ℚ) - (b - 1) * |f x| := by
    apply mul_left_cancel₀ hc.ne'
    rw [hb] at ee ⊢
    linarith only [ee]
  have bp : (0 : ℚ) < b := pos_of_mul_pos_right (hb ▸ abs_pos.mpr hx) hc.le
  have bl : (b : ℚ) < 3 := by
    by_contra! ht
    have lo := mul_nonneg (show 0 ≤ (b : ℚ) - 3 by linarith) (show 0 ≤ 1 - |f x| by linarith)
    linarith only [lo, en, hs, h.lt]
  have bi : 0 < b := by exact_mod_cast bp
  have bj : b < 3 := by exact_mod_cast bl
  rcases (show b = 1 ∨ b = 2 by omega) with rfl | rfl
  · exact h.fail ⟨0, by norm_num at en ⊢; linarith⟩
  apply h.fail
  refine ⟨a, ?_⟩
  rw [en, hb, div_pow]
  unfold c
  push_cast
  ring

/-- A translate of a spectrum occupying more than half the dual must meet it. -/
theorem dense_pair (f : V → ℚ) (h : Obstruction f) (x : V) (ha : Aligned f x)
    (hd : 1 / 2 < |f x|) (v : Module.Dual F V) :
    ∃ p, W f p ≠ 0 ∧ W f (p + v) ≠ 0 := by
  let _ := finiteDual V
  have hs : (∑ p, |W f p|) = (Fintype.card V : ℚ) * |f x| := by
    rw [← energy f h x ha, ← parseval]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : W f p = 0
    · simp [hp]
    rw [← sq_abs, unit_spectrum h.grid h.lt p hp, one_pow]
  by_contra! disj
  have hi : (∑ p, (|W f p| + |W f (p + v)|)) ≤ ∑ _ : Module.Dual F V, (1 : ℚ) := by
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : W f p = 0
    · by_cases hq : W f (p + v) = 0
      · simp [hp, hq]
      simp [hp, unit_spectrum h.grid h.lt _ hq]
    simp [unit_spectrum h.grid h.lt p hp, disj p hp]
  have he : (∑ p, |W f (p + v)|) = ∑ p, |W f p| :=
    Equiv.sum_comp (Equiv.addRight v) (fun p => |W f p|)
  rw [Finset.sum_add_distrib, he, hs, Finset.sum_const, Finset.card_univ, card_dual,
    nsmul_eq_mul, mul_one] at hi
  have hl := mul_lt_mul_of_pos_left hd (show (0 : ℚ) < Fintype.card V from
    Nat.cast_pos.mpr Fintype.card_pos)
  linarith only [hl, hi]

/-- At every nonzero frequency the corrected transform of the absolute
weights is the same. -/
theorem dense_coeff (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2)
    (x : V) (ha : Aligned f x) (hd : 1 / 2 < |f x|) (v : Module.Dual F V)
    (hv : v ≠ 0) : W (fun y => |f y|) v * chi v x = mass f - 1 := by
  obtain ⟨p, hp, hq⟩ := dense_pair f h x ha hd v
  let q := p + v
  have he : p + q = v := by unfold q; rw [← add_assoc, add_self, zero_add]
  have hn : p ≠ q := by
    intro e
    exact hv (he.symm.trans (by rw [e, add_self]))
  have hu := corrected_abs f q (unit_spectrum h.grid h.lt q hq) x
  have hm : W f p * W f q * chi (p + q) x = 1 := by
    rw [chi_add, mul_mul_mul_comm, ha p q hp hq, ← abs_mul_abs_self, hu, mul_one]
  have hs : chi (p + q) x = W f p * W f q := by
    calc
      _ = (W f p * W f q * chi (p + q) x) * chi (p + q) x := by rw [hm, one_mul]
      _ = _ := by rw [mul_assoc, chi_sq, mul_one]
  have e := one p q hp hq hn
  rw [← he, hs]
  unfold dist at e
  linarith only [e]

/-- Summing the first and second moments of the corrected absolute spectrum
gives a quadratic with roots 1 and 2 - 2 / |V|. -/
theorem dense (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2)
    (x : V) (ha : Aligned f x) (hd : 1 / 2 < |f x|) : False := by
  let _ := finiteDual V
  let u := fun v => W (fun y => |f y|) v * chi v x
  have hs : (∑ v, u v) = (Fintype.card V : ℚ) * |f x| := inverse (fun y => |f y|) x
  have he : (∑ v, u v ^ 2) = (Fintype.card V : ℚ) * |f x| := by
    calc
      _ = ∑ v, W (fun y => |f y|) v ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold u
        rw [mul_pow, sq (chi v x), chi_sq, mul_one]
      _ = _ := by rw [parseval]; simp only [sq_abs, energy f h x ha]
  have h0 : u 0 = mass f := by simp [u, W_zero, chi, mass]
  have h1 (v : Module.Dual F V) : u v = (mass f - 1) + if v = 0 then 1 else 0 := by
    by_cases hv : v = 0
    · simp [hv, h0]
    rw [ite_eq_right hv, add_zero]
    exact dense_coeff f h one x ha hd v hv
  have h2 (v : Module.Dual F V) : u v ^ 2 =
      (mass f - 1) * u v + if v = 0 then mass f else 0 := by
    by_cases hv : v = 0
    · rw [hv, h0, ite_eq_left rfl]; ring
    rw [h1, ite_eq_right hv, ite_eq_right hv, add_zero, add_zero, sq]
  have a : (Fintype.card V : ℚ) * |f x| = Fintype.card V * (mass f - 1) + 1 := by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => h1 v)
    rw [hs] at e
    simpa [Finset.sum_add_distrib, card_dual, mul_sub] using e
  have b : (Fintype.card V : ℚ) * |f x| = (mass f - 1) *
      (Fintype.card V * |f x|) + mass f := by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => h2 v)
    rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hs] at e
    simpa using e
  rw [a] at b
  have roots : (mass f - 1) * (Fintype.card V * (mass f - 2) + 2 : ℚ) = 0 := by
    linarith only [b]
  rcases mul_eq_zero.mp roots with e | e
  · exact h.fail ⟨0, by norm_num; linarith⟩
  rw [card_eq_pow V] at e
  push_cast at e
  cases n : Module.finrank F V with
  | zero =>
    rw [n, pow_zero] at e
    linarith only [e, h.pos]
  | succ k =>
    rw [n, pow_succ] at e
    apply h.fail
    refine ⟨k, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0))
    rw [sub_mul, ← mul_pow]
    norm_num
    linarith only [e]

end Centre

theorem centre_case (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2)
    (x : V) (hx : f x ≠ 0) (ha : Aligned f x) : False := by
  rcases le_or_gt |f x| (1 / 2) with hs | hd
  · obtain ⟨a, hu⟩ := single_class_flat f h one
    exact Centre.sparse f h x hx ha a
      (fun y hy hn => hu y hn (fun he => hy (centre_unique f h y x he ha))) hs
  exact Centre.dense f h one x ha hd

end BinaryWalsh
#print axioms BinaryWalsh.Centre.energy
#print axioms BinaryWalsh.Centre.integral
#print axioms BinaryWalsh.Centre.sparse
#print axioms BinaryWalsh.Centre.dense_pair
#print axioms BinaryWalsh.Centre.dense_coeff
#print axioms BinaryWalsh.Centre.dense
#print axioms BinaryWalsh.centre_case
