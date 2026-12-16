import Trade.WalshPairs
noncomputable section
open scoped Classical
namespace BinaryWalsh
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    {f : V → ℚ} {p q r : Module.Dual F V}

theorem mask_mismatch (hp : |W f p| = 1) {x : V}
    (hne : W f p * chi p x ≠ W f q * chi q x) :
    mask f (p+q) (W f p * W f q) x = f x := by
  apply ite_eq_right
  intro eq
  rw [chi_add] at eq
  have sq : W f p * W f p = 1 := by rw [← abs_mul_abs_self,hp,mul_one]
  apply hne
  calc
    _ = W f p * (chi p x * chi q x) * chi q x := by rw [mul_assoc, mul_assoc, chi_sq, mul_one]
    _ = _ := by rw [eq, ← mul_assoc, sq, one_mul]

namespace Obstruction
variable (h : Obstruction f)
include h

theorem half_match (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hr : W f r ≠ 0)
    (hd : dist f p q = 1/2) (hz : W f (p+q+r) = 0) {x : V}
    (hne : W f p * chi p x ≠ W f q * chi q x) : ¬ bad f r x := by
  have u := unit_spectrum h.grid h.lt
  let g := mask f (p+q) (W f p * W f q)
  have hm : mass g = 1/2 := (pair_mass f p q (u _ hp) (u _ hq)).trans hd
  have ha : |W f p * W f q| = 1 := by rw [abs_mul,u _ hp,u _ hq,mul_one]
  have he := W_mask f (p+q) ha r
  rw [add_comm r (p+q),hz,mul_zero,sub_zero] at he
  have w : W g r = W f r / 2 := by unfold g; linarith
  have a : |W g r| = mass g := by
    rw [hm,w]
    rcases (abs_eq (by decide : (0:ℚ) ≤ 1)).mp (u _ hr) with e|e <;> rw [e] <;> norm_num
  have t := saturated_match g r a x
  have v : g x = f x := mask_mismatch (u _ hp) hne
  rw [w,hm,v] at t
  unfold bad
  linarith [abs_nonneg (f x)]

theorem cross_lower (hp : W f p ≠ 0) (hq : W f q ≠ 0)
    (ne : p ≠ q) (no : dist f p q ≠ 1/2) : 3/4 ≤ dist f p q := by
  rcases (h.discrete _ _ hp hq ne).resolve_left no with e|e <;> linarith

theorem closed_sign (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hr : W f r ≠ 0)
    (hz : W f (p+q+r) ≠ 0) : W f p * W f q * W f r * W f (p+q+r) = 1 := by
  have u := unit_spectrum h.grid h.lt
  have a : |W f p * W f q| = 1 := by rw [abs_mul,u _ hp,u _ hq,mul_one]
  have sign : |W f p * W f q * W f r * W f (p+q+r)| = 1 := by
    rw [abs_mul,abs_mul,a,u _ hr,u _ hz,mul_one,mul_one]
  rcases (abs_eq (by decide : (0:ℚ) ≤ 1)).mp sign with e|e
  · exact e
  have hb := (abs_W_le_mass (mask f (p+q) (W f p * W f q)) r).trans_lt
    ((pair_mass f p q (u _ hp) (u _ hq)).trans_lt (h.upper _ _ hp hq))
  have w := W_mask f (p+q) a r
  rw [add_comm r (p+q)] at w
  have sq : W f r * W f r = 1 := by rw [← abs_mul_abs_self,u _ hr,mul_one]
  have hh : W f r * W (mask f (p+q) (W f p * W f q)) r = 1 := by
    linarith only [congrArg (fun t => W f r * t) w,e,sq]
  have m := congrArg abs hh
  rw [abs_mul,u _ hr,one_mul,abs_one] at m
  exact (hb.ne m).elim

theorem unique_cross_pair (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hr : W f r ≠ 0)
    (far : 3/4 ≤ dist f p q) (rp : r ≠ p) (rq : r ≠ q) : W f (p+q+r) = 0 := by
  have u := unit_spectrum h.grid h.lt
  have a := h.bounds p r hp hr rp.symm
  have b := h.bounds q r hq hr rq.symm
  have sum : 5/4 ≤ dist f p r + dist f q r := by
    by_cases e : dist f p r = 1/2
    · have b' := h.bounds r q hr hq rq
      let _ := finiteDual V
      have l := equidistant f h.grid p r q (u _ hp) (u _ hr) (u _ hq) e
        (by linarith) (h.upper _ _ hp hq) b'.1 b'.2
      rw [dist_symm _ r q] at l
      linarith
    · linarith [h.cross_lower hp hr rp.symm e,b.1]
  by_contra hz
  have n := triple_nonneg f p q r
  rw [triple_eq _ _ _ _ (u _ hp) (u _ hq) (u _ hr), h.closed_sign hp hq hr hz] at n
  linarith [h.lt]

theorem matching (hp : W f p ≠ 0) (hq : W f q ≠ 0) (hr : W f r ≠ 0)
    (pq : 3/4 ≤ dist f p q) (pr : 3/4 ≤ dist f p r) (qr : 3/4 ≤ dist f q r) :
    dist f p q = 3/4 ∨ dist f p r = 3/4 := by
  have u := unit_spectrum h.grid h.lt
  have pq' : p ≠ q := by rintro rfl; rw [dist_self _ _ (u _ hp)] at pq; norm_num at pq
  have pr' : p ≠ r := by rintro rfl; rw [dist_self _ _ (u _ hp)] at pr; norm_num at pr
  have qr' : q ≠ r := by rintro rfl; rw [dist_self _ _ (u _ hq)] at qr; norm_num at qr
  have n := triple_nonneg f p q r
  rw [triple_eq _ _ _ _ (u _ hp) (u _ hq) (u _ hr),
    h.unique_cross_pair hp hq hr pq pr'.symm qr'.symm, mul_zero] at n
  by_contra! no
  have a := ((h.discrete _ _ hp hq pq').resolve_left (by linarith)).resolve_left no.1
  have b := ((h.discrete _ _ hp hr pr').resolve_left (by linarith)).resolve_left no.2
  linarith [h.lt]

end Obstruction
end BinaryWalsh
#print axioms BinaryWalsh.mask_mismatch
#print axioms BinaryWalsh.Obstruction.half_match
#print axioms BinaryWalsh.Obstruction.cross_lower
#print axioms BinaryWalsh.Obstruction.closed_sign
#print axioms BinaryWalsh.Obstruction.unique_cross_pair
#print axioms BinaryWalsh.Obstruction.matching
