import Trade.WalshDescent
import Trade.WalshMetric

/-! For one distance class, all noncentral support points have equal dyadic amplitude. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem centre_unique (f : V → ℚ) (h : Obstruction f) (x y : V)
    (hx : Aligned f x) (hy : Aligned f y) : x = y := by
  let _ := finiteDual V
  obtain ⟨q, hq⟩ := exists_frequency f h.pos.ne'
  by_contra ne
  have hn : x + y ≠ 0 := fun e => ne (add_right_cancel (e.trans (add_self y).symm))
  obtain ⟨p, hp, hd⟩ := h.dual _ hn q
  have he : p (x + y) = q (x + y) := aligned_diff f hq hx hy p hp
  exact hd (by simp [chi, he])

/-- A single disagreement slice of mass one half saturates its spectral grid. -/
theorem flat_slice (f : V → ℚ) (h : Obstruction f) (p q : Module.Dual F V)
    (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hd : dist f p q = 1 / 2) :
    ∃ a : ℕ, ∀ x, f x ≠ 0 → W f p * chi p x ≠ W f q * chi q x →
      |f x| = (1 / 2 : ℚ) / 2 ^ a := by
  let _ := finiteDual V
  have up := unit_spectrum h.grid h.lt p hp
  have uq := unit_spectrum h.grid h.lt q hq
  have ha : |W f p * W f q| = 1 := by rw [abs_mul, up, uq, one_mul]
  have hm : mass (mask f (p + q) (W f p * W f q)) = 1 / 2 := by
    unfold dist at hd
    linarith only [mass_mask f (p + q) ha, hd]
  obtain ⟨a, hu⟩ := minimal_integral _ (by norm_num : (0 : ℚ) < 1 / 2) hm
    (cut_grid f (p + q) ha h.grid)
  refine ⟨a, fun x hx ne => ?_⟩
  have hm' : mask f (p + q) (W f p * W f q) x = f x := by
    apply ite_eq_right
    intro he
    apply ne
    have hs : W f p * W f p = 1 := by rw [← abs_mul_abs_self, up, mul_one]
    calc
      W f p * chi p x = W f p * (chi (p + q) x * chi q x) := by
        rw [chi_add, mul_assoc (chi p x), chi_sq, mul_one]
      _ = _ := by rw [he, ← mul_assoc, ← mul_assoc, hs, one_mul]
  rw [← hm']
  exact hu x (hm' ▸ hx)

/-- Otherwise the two disagreement masses would add to a distance of one. -/
theorem half_slices_meet (f : V → ℚ) (h : Obstruction f) (p q r : Module.Dual F V)
    (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hr : W f r ≠ 0)
    (dpq : dist f p q = 1 / 2) (dpr : dist f p r = 1 / 2) :
    ∃ x, f x ≠ 0 ∧ W f p * chi p x ≠ W f q * chi q x ∧
      W f p * chi p x ≠ W f r * chi r x := by
  have up := unit_spectrum h.grid h.lt p hp
  have uq := unit_spectrum h.grid h.lt q hq
  have ur := unit_spectrum h.grid h.lt r hr
  by_contra! disj
  have he : dist f p q + dist f p r = dist f q r := by
    rw [dist_eq f p q up uq, dist_eq f p r up ur, dist_eq f q r uq ur,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hz : f x = 0
    · simp [hz]
    by_cases eq : W f p * chi p x = W f q * chi q x
    · simp [eq]
    have er : W f p * chi p x = W f r * chi r x := disj x hz eq
    have ne : W f q * chi q x ≠ W f r * chi r x := fun e => eq (er.trans e.symm)
    simp [er, ne, ne.symm]
  linarith only [dist_le_mass_sub_one f q r uq ur, h.lt, he, dpq, dpr]

theorem single_class_flat (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2) :
    ∃ a : ℕ, ∀ x, f x ≠ 0 → ¬ Aligned f x → |f x| = (1 / 2 : ℚ) / 2 ^ a := by
  let _ := finiteDual V
  obtain ⟨p, hp⟩ := exists_frequency f h.pos.ne'
  have other (x : V) (hx : ¬ Aligned f x) :
      ∃ q, W f q ≠ 0 ∧ p ≠ q ∧ W f p * chi p x ≠ W f q * chi q x := by
    by_contra! he
    have allq (q : Module.Dual F V) (hq : W f q ≠ 0) :
        W f p * chi p x = W f q * chi q x := by
      by_cases e : p = q
      · rw [e]
      exact he q hq e
    exact hx (fun q r hq hr => (allq q hq).symm.trans (allq r hr))
  by_cases hn : ∃ y, ¬ Aligned f y
  · obtain ⟨y, hy⟩ := hn
    obtain ⟨q, hq, pq, _⟩ := other y hy
    have dpq := one p q hp hq pq
    obtain ⟨a, ha⟩ := flat_slice f h p q hp hq dpq
    refine ⟨a, fun x hx nx => ?_⟩
    obtain ⟨r, hr, pr, er⟩ := other x nx
    have dpr := one p r hp hr pr
    obtain ⟨b, hb⟩ := flat_slice f h p r hp hr dpr
    obtain ⟨z, hz, nzq, nzr⟩ := half_slices_meet f h p q r hp hq hr dpq dpr
    exact (hb x hx er).trans ((hb z hz nzr).symm.trans (ha z hz nzq))
  exact ⟨0, fun x _ nx => (hn ⟨x, nx⟩).elim⟩

end BinaryWalsh
#print axioms BinaryWalsh.centre_unique
#print axioms BinaryWalsh.flat_slice
#print axioms BinaryWalsh.half_slices_meet
#print axioms BinaryWalsh.single_class_flat
