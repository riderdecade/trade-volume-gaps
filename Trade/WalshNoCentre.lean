import Trade.WalshFlat
import Trade.WalshPairs
import Trade.WalshMajority
import Trade.WalshTriangles

/-!
# The single-class case without a centre

For a nonzero difference d, all the spectral products with displacement d
have the same sign. In the flat case the square transform then counts the
intersection of the spectrum with its translate. This intersection has size
strictly less than half the spectrum, contradicting the matching majority.
-/
noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem no_centre_frequencies (f : V → ℚ) (h : Obstruction f)
    (none : ∀ x, f x ≠ 0 → ¬ Aligned f x) :
    ∃ p q, W f p ≠ 0 ∧ W f q ≠ 0 ∧ p ≠ q := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ((mass_pos_iff f).mp h.pos)
  by_contra! he
  exact none x hx (fun p q hp hq => by rw [he p q hp hq])

/-- At distance one half the signed Fourier coefficient of the mass
function is fixed by the total mass. -/
theorem half_correlation (f : V → ℚ) (p q : Module.Dual F V)
    (hd : dist f p q = 1 / 2) :
    W f p * W f q * W (fun x => |f x|) (p + q) = mass f - 1 := by
  unfold dist at hd
  linarith

section
variable [Fintype (Module.Dual F V)]

theorem flat_spectrum_card (f : V → ℚ) (h : Obstruction f)
    (S : Finset (Module.Dual F V)) (hS : S = univ.filter (fun p => W f p ≠ 0))
    {c : ℚ} (hsq : ∀ x, f x ^ 2 = c * |f x|) :
    (S.card : ℚ) = (Fintype.card V : ℚ) * c * mass f := by
  calc
    _ = ∑ _ ∈ S, (1 : ℚ) := by simp
    _ = ∑ p ∈ S, W f p ^ 2 := by
      refine sum_congr rfl fun p hp => ?_
      rw [hS] at hp
      rw [← sq_abs, unit_spectrum h.grid h.lt p (mem_filter.mp hp).2, one_pow]
    _ = ∑ p, W f p ^ 2 := by
      rw [hS]
      exact sum_filter_of_ne fun p _ hn hz => hn (by simp [hz])
    _ = _ := by
      rw [parseval, mul_assoc, mass]
      simp only [hsq, ← mul_sum]

/-- Count all representations of p+q by ordered spectral pairs. -/
theorem flat_intersection_card (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2)
    (S : Finset (Module.Dual F V)) (hS : S = univ.filter (fun p => W f p ≠ 0))
    {c : ℚ} (hsq : ∀ x, f x ^ 2 = c * |f x|) (p q : Module.Dual F V)
    (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hne : p ≠ q) :
    ((S.filter (fun r => W f (r + (p + q)) ≠ 0)).card : ℚ) =
      (Fintype.card V : ℚ) * c * (mass f - 1) := by
  have hd := one p q hp hq hne
  have up := unit_spectrum h.grid h.lt p hp
  have uq := unit_spectrum h.grid h.lt q hq
  have hmass : 1 < mass f := by linarith only [hd, dist_le_mass_sub_one f p q up uq]
  have hc := half_correlation f p q hd
  have hnonzero : W (fun x => |f x|) (p + q) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hc
    linarith
  let T := S.filter (fun r => W f (r + (p + q)) ≠ 0)
  have same (r : Module.Dual F V) (hr : r ∈ T) :
      W f r * W f (r + (p + q)) = W f p * W f q := by
    obtain ⟨hr₁, hr₂⟩ := mem_filter.mp hr
    rw [hS] at hr₁
    have hr₀ := (mem_filter.mp hr₁).2
    have ne : r ≠ r + (p + q) := by
      intro eq
      have hz : p + q = 0 := add_left_cancel (eq.symm.trans (add_zero r).symm)
      exact hne (add_right_cancel (hz.trans (add_self q).symm))
    have he := half_correlation _ _ _ (one r _ hr₀ hr₂ ne)
    rw [← add_assoc r r (p + q), add_self, zero_add] at he
    exact mul_right_cancel₀ hnonzero (he.trans hc.symm)
  have ht : (T.card : ℚ) * (W f p * W f q) =
      (Fintype.card V : ℚ) * c * W (fun x => |f x|) (p + q) := by
    calc
      _ = ∑ _ ∈ T, W f p * W f q := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ r ∈ T, W f r * W f (r + (p + q)) :=
        sum_congr rfl fun r hr => (same r hr).symm
      _ = ∑ r, W f r * W f (r + (p + q)) := by
        unfold T
        rw [sum_filter_of_ne (fun _ _ hn => right_ne_zero_of_mul hn), hS]
        exact sum_filter_of_ne fun _ _ hn => left_ne_zero_of_mul hn
      _ = _ := by
        rw [square_coeff, mul_assoc]
        congr 1
        unfold W
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by simp only [hsq, mul_assoc]
  have hh : (W f p * W f q) * (W f p * W f q) = 1 := by
    rw [← abs_mul_abs_self, abs_mul, up, uq, mul_one, one_mul]
  change (T.card : ℚ) = _
  calc
    _ = (T.card : ℚ) * (W f p * W f q) * (W f p * W f q) := by rw [mul_assoc, hh, mul_one]
    _ = _ := by rw [ht, ← hc]; ring

theorem no_centre_intersection_lt (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2)
    (none : ∀ x, f x ≠ 0 → ¬ Aligned f x)
    (S : Finset (Module.Dual F V)) (hS : S = univ.filter (fun p => W f p ≠ 0))
    (p q : Module.Dual F V) (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hne : p ≠ q) :
    2 * (S.filter (fun r => W f (r + (p + q)) ≠ 0)).card < S.card := by
  obtain ⟨a, ha⟩ := single_class_flat f h one
  let c : ℚ := (1 / 2) / 2 ^ a
  have hc : 0 < c := div_pos (by norm_num) (pow_pos (by norm_num) _)
  have hsq (x : V) : f x ^ 2 = c * |f x| := by
    by_cases hx : f x = 0
    · simp [hx]
    have e : |f x| = c := ha x hx (none x hx)
    rw [← sq_abs, ← e, sq]
  have he : 2 * ((S.filter (fun r => W f (r + (p + q)) ≠ 0)).card : ℚ) < (S.card : ℚ) := by
    rw [flat_spectrum_card f h S hS hsq, flat_intersection_card f h one S hS hsq p q hp hq hne,
      mul_left_comm (2 : ℚ)]
    exact mul_lt_mul_of_pos_left (by linarith only [h.lt])
      (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hc)
  exact_mod_cast he
end

/-- At a joint defect, every matching frequency r must have its partner
r+p+q. A missing partner would force p to match on the (q,r)-slice. -/
theorem no_centre_case (f : V → ℚ) (h : Obstruction f)
    (one : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q → dist f p q = 1 / 2)
    (none : ∀ x, f x ≠ 0 → ¬ Aligned f x) : False := by
  let _ := finiteDual V
  let S := univ.filter (fun p => W f p ≠ 0)
  have hu (r : Module.Dual F V) (hr : r ∈ S) : |W f r| = 1 :=
    unit_spectrum h.grid h.lt r (mem_filter.mp hr).2
  obtain ⟨p, q, hp, hq, hne⟩ := no_centre_frequencies f h none
  obtain ⟨x, bp, bq⟩ := h.overlap p q hp hq hne
  have small := no_centre_intersection_lt f h one none S rfl p q hp hq hne
  have minor := strict_majority f S rfl hu x (bad_ne_zero bp)
  have matchSub : S.filter (fun r => ¬ bad f r x) ⊆
      S.filter (fun r => W f (r + (p + q)) ≠ 0) := by
    intro r hgood
    obtain ⟨hrS, good⟩ := mem_filter.mp hgood
    have hr := (mem_filter.mp hrS).2
    have ne : q ≠ r := fun e => good (e ▸ bq)
    have diff : W f q * chi q x ≠ W f r * chi r x := by
      intro e
      apply good
      unfold bad at bq ⊢
      rwa [mul_assoc, ← e, ← mul_assoc]
    refine mem_filter.mpr ⟨hrS, ?_⟩
    intro hz
    have hz' : W f (q + r + p) = 0 := by
      rw [show q + r + p = r + (p + q) by rw [add_comm q r, add_assoc, add_comm q p]]
      exact hz
    exact h.half_match hq hr hp (one q r hq hr ne) hz' diff bp
  have cover := card_filter_add_card_filter_not (s := S) (fun r => bad f r x)
  have bound := card_le_card matchSub
  omega

end BinaryWalsh
#print axioms BinaryWalsh.no_centre_frequencies
#print axioms BinaryWalsh.half_correlation
#print axioms BinaryWalsh.flat_spectrum_card
#print axioms BinaryWalsh.flat_intersection_card
#print axioms BinaryWalsh.no_centre_intersection_lt
#print axioms BinaryWalsh.no_centre_case
