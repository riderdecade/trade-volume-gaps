import Trade.WalshCosets
import Trade.WalshPairs

/-! The three-quarter slice. On the remaining frequencies the spectrum of
the slice splits into two translates. Each resulting group has the same size,
and distinct groups have disjoint defects on the slice. -/

noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh.Slice

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

def S (f : V → ℚ) : Finset (Module.Dual F V) := univ.filter fun p => W f p ≠ 0

def R (f : V → ℚ) (p q : Module.Dual F V) := ((S f).erase p).erase q

def H (f : V → ℚ) (p q : Module.Dual F V) := mask f (p+q) (W f p * W f q)

def group (f : V → ℚ) (p q r : Module.Dual F V) :=
  (R f p q).filter fun s => r+s ∈ constantChars (H f p q)

structure Data (f : V → ℚ) (p q : Module.Dual F V) : Prop where
  obs : Obstruction f
  hp : p ∈ S f
  hq : q ∈ S f
  distance : dist f p q = 3/4
  unique : ∀ r ∈ S f, r ≠ p → r ≠ q → W f (p+q+r) = 0

variable {f : V → ℚ} {p q r s : Module.Dual F V}

theorem mem_S : r ∈ S f ↔ W f r ≠ 0 := by simp [S]

theorem mem_R : r ∈ R f p q ↔ r ≠ q ∧ r ≠ p ∧ r ∈ S f := by simp [R]

theorem mem_group :
    s ∈ group f p q r ↔ s ∈ R f p q ∧ r+s ∈ constantChars (H f p q) := mem_filter

theorem group_self (hr : r ∈ R f p q) : r ∈ group f p q r := by
  refine mem_group.mpr ⟨hr, ?_⟩
  rw [add_self, mem_constantChars]
  exact ⟨1, by simp [chi]⟩

theorem group_eq (same : r+s ∈ constantChars (H f p q)) :
    group f p q r = group f p q s := by
  ext z
  rw [mem_group, mem_group]
  refine and_congr_right fun _ => ⟨fun a => ?_, fun a => ?_⟩
  · rw [add_comm r s] at same
    simpa only [add_assoc, ← add_assoc r r z, add_self, zero_add] using
      constantChars_add _ same a
  · simpa only [add_assoc, ← add_assoc s s z, add_self, zero_add] using
      constantChars_add _ same a

variable (u : Data f p q)
include u

private theorem unit (hr : r ∈ S f) : |W f r| = 1 :=
  unit_spectrum u.obs.grid u.obs.lt _ (mem_S.mp hr)

private theorem unit_sq (hr : r ∈ S f) : W f r * W f r = 1 := by
  rw [← abs_mul_abs_self, unit u hr, mul_one]

private theorem unit_pair : |W f p * W f q| = 1 := by
  rw [abs_mul, unit u u.hp, unit u u.hq, one_mul]

theorem slice_mass : mass (H f p q) = 3/4 :=
  (pair_mass f p q (unit u u.hp) (unit u u.hq)).trans u.distance

theorem slice_shift (hr : r ∈ R f p q) : W f (r + (p+q)) = 0 := by
  obtain ⟨hq, hp, hs⟩ := mem_R.mp hr
  rw [add_comm r, u.unique r hs hp hq]

theorem slice_coeff (hr : r ∈ R f p q) : 2 * W (H f p q) r = W f r := by
  rw [H, W_mask _ _ (unit_pair u), slice_shift u hr, mul_zero, sub_zero]

theorem slice_disjoint :
    Disjoint (R f p q) ((R f p q).image (· + (p+q))) := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz'
  exact mem_S.mp (mem_R.mp hz).2.2 (slice_shift u hr)

private theorem endpoints :
    W (H f p q) p = 0 ∧ W (H f p q) q = 0 := by
  have a := W_mask f (p+q) (unit_pair u) p
  have b := W_mask f (p+q) (unit_pair u) q
  rw [← add_assoc, add_self, zero_add, mul_assoc, unit_sq u u.hq, mul_one] at a
  rw [add_comm p q, ← add_assoc, add_self, zero_add, mul_right_comm, unit_sq u u.hp,
    one_mul] at b
  unfold H
  rw [add_comm q p] at b
  constructor <;> linarith only [a, b]

theorem slice_support (z : Module.Dual F V) :
    W (H f p q) z ≠ 0 ↔ z ∈ R f p q ∪ (R f p q).image (· + (p+q)) := by
  have orig {r} (hr : r ∈ R f p q) : W (H f p q) r ≠ 0 := by
    intro e
    exact mem_S.mp (mem_R.mp hr).2.2 (by rw [← slice_coeff u hr, e, mul_zero])
  have shift (w : Module.Dual F V) (hw : W (H f p q) (w + (p+q)) ≠ 0) :
      W (H f p q) w ≠ 0 := by
    intro e
    apply hw
    rw [W_shift_constant (H f p q) w (p+q) (fun x hx => mask_side (unit_pair u) x hx), e, mul_zero]
  constructor
  · intro ne
    have left {r} (hr : W (H f p q) r ≠ 0) (hs : W f r ≠ 0) : r ∈ R f p q := by
      refine mem_R.mpr ⟨?_, ?_, mem_S.mpr hs⟩
      · exact fun h => hr (h.symm ▸ (endpoints u).2)
      · exact fun h => hr (h.symm ▸ (endpoints u).1)
    by_cases ez : W f z = 0
    · have nz := shift (z+(p+q)) (by rwa [add_assoc, add_self, add_zero])
      refine mem_union_right _ (mem_image.mpr ⟨z+(p+q), left nz ?_, by
        rw [add_assoc, add_self, add_zero]⟩)
      intro e
      have m := W_mask f (p+q) (unit_pair u) z
      rw [ez, e, mul_zero] at m
      exact ne (by unfold H; linarith)
    · exact mem_union_left _ (left ne ez)
  · intro hz
    rcases mem_union.mp hz with hz | hz
    · exact orig hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    exact shift _ (by rw [add_assoc, add_self, add_zero]; exact orig hr)

/-- Every remaining group is exactly half a coset of the constant characters. -/
theorem group_count (hr : r ∈ R f p q) :
    2 * (group f p q r).card = (constantChars (H f p q)).card := by
  have hd : p+q ∈ constantChars (H f p q) :=
    (mem_constantChars _ _).mpr ⟨_, fun x hx => mask_side (unit_pair u) x hx⟩
  exact coset_count _ _ _ hd (slice_support u) (slice_disjoint u) hr

theorem same_iff (hr : r ∈ R f p q) (hs : s ∈ R f p q) :
    r+s ∈ constantChars (H f p q) ↔
      ∀ x, H f p q x ≠ 0 → W f r * chi r x = W f s * chi s x := by
  refine corrected_iff _ _ (W f) (fun z hz => ?_) (fun z hz => ?_) hr hs
  · exact (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (unit u (mem_R.mp hz).2.2)
  · have a := congrArg (fun w => W f z * w) (slice_coeff u hz)
    linarith only [a, unit_sq u (mem_R.mp hz).2.2]

/-- Scaling the slice by two returns to the unit grid and restores the
original coefficients on R. -/
private def scaled (f : V → ℚ) (p q : Module.Dual F V) (x : V) := 2 * H f p q x

private theorem scaled_grid : Grid (scaled f p q) 1 :=
  double_grid _ (cut_grid f (p+q) (unit_pair u) u.obs.grid)

private theorem scaled_mass : mass (scaled f p q) = 3/2 := by
  unfold scaled
  rw [double_mass, slice_mass u]
  norm_num

private theorem scaled_coeff (hr : r ∈ R f p q) : W (scaled f p q) r = W f r := by
  rw [← slice_coeff u hr]
  simp [W, scaled, mul_assoc, mul_sum]

private theorem scaled_unit (hr : r ∈ R f p q) : |W (scaled f p q) r| = 1 := by
  rw [scaled_coeff u hr, unit u (mem_R.mp hr).2.2]

private theorem scaled_bad_mass (hr : r ∈ R f p q) :
    (∑ x, if bad (scaled f p q) r x then |scaled f p q x| else 0) = 1/4 := by
  rw [bad_mass _ _ (scaled_unit u hr), scaled_mass u]
  norm_num

omit u [Fintype (Module.Dual F V)] in
private theorem slice_val {x : V} (hx : H f p q x ≠ 0) : H f p q x = f x := by
  unfold H mask at *
  split <;> simp_all

private theorem scaled_bad (hr : r ∈ R f p q) (x : V) :
    bad (scaled f p q) r x ↔ H f p q x ≠ 0 ∧ bad f r x := by
  unfold bad
  rw [scaled_coeff u hr]
  by_cases hx : H f p q x = 0
  · simp [scaled, hx]
  rw [and_iff_right hx, scaled, slice_val hx]
  constructor <;> intro hlt <;> linarith only [hlt]

/-- The defect of each remaining frequency has mass one eighth on the slice. -/
theorem defect_mass (hr : r ∈ R f p q) :
    (∑ x, if H f p q x ≠ 0 ∧ bad f r x then |f x| else 0) = 1/8 := by
  have dbl : 2 * (∑ x, if H f p q x ≠ 0 ∧ bad f r x then |f x| else 0) = 1/4 := by
    rw [← scaled_bad_mass u hr, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [scaled_bad u hr x]
    by_cases hx : H f p q x = 0
    · simp [hx]
    simp [scaled, slice_val hx, abs_mul, mul_ite]
  linarith

/-- A common group contributes an entire eighth to the original overlap.
At distance at least three quarters that would require mass at least two. -/
theorem same_half (hr : r ∈ R f p q) (hs : s ∈ R f p q) (ne : r ≠ s)
    (same : r+s ∈ constantChars (H f p q)) : dist f r s = 1/2 := by
  have lower : 1/8 ≤ double f r s := by
    rw [← defect_mass u hr]
    refine sum_le_sum fun x _ => ?_
    split
    · rename_i hx
      have eq := (same_iff u hr hs).mp same x hx.1
      have hb : bad f s x := by
        unfold bad
        rw [mul_assoc, ← eq, ← mul_assoc]
        exact hx.2
      rw [ite_eq_left (And.intro hx.2 hb)]
    · split
      · exact abs_nonneg _
      · exact le_rfl
  rw [double_eq _ _ _ (unit u (mem_R.mp hr).2.2) (unit u (mem_R.mp hs).2.2)] at lower
  rcases u.obs.discrete r s (mem_S.mp (mem_R.mp hr).2.2) (mem_S.mp (mem_R.mp hs).2.2) ne
    with half | three | high
  · exact half
  · linarith only [lower, three, u.obs.lt]
  · linarith only [lower, high, u.obs.lt]

private theorem scaled_far (hr : r ∈ R f p q) (hs : s ∈ R f p q)
    (diff : r+s ∉ constantChars (H f p q)) : 1/2 ≤ dist (scaled f p q) r s := by
  refine (zero_or_half _ (scaled_grid u) _ _ (scaled_unit u hr) (scaled_unit u hs)).resolve_left ?_
  intro e
  apply diff
  apply (same_iff u hr hs).mpr
  intro x hx
  rw [dist_eq _ _ _ (scaled_unit u hr) (scaled_unit u hs), scaled_coeff u hr,
    scaled_coeff u hs] at e
  have atx := (sum_eq_zero_iff_of_nonneg (fun y _ =>
    show (0:ℚ) ≤ if W f r * chi r y ≠ W f s * chi s y then |scaled f p q y| else 0 by
      split <;> simp [abs_nonneg])).mp e x (mem_univ _)
  by_contra ne
  rw [ite_eq_left ne] at atx
  exact (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hx) (abs_eq_zero.mp atx)

private theorem scaled_disjoint (hr : r ∈ R f p q) (hs : s ∈ R f p q)
    (diff : r+s ∉ constantChars (H f p q)) (x : V)
    (hx : bad (scaled f p q) r x) (hy : bad (scaled f p q) s x) : False := by
  have lb : |scaled f p q x| ≤ double (scaled f p q) r s := by
    unfold double
    have le := single_le_sum (s := univ)
      (f := fun y => if bad (scaled f p q) r y ∧ bad (scaled f p q) s y then |scaled f p q y| else 0)
      (fun y _ => by split <;> simp [abs_nonneg]) (mem_univ x)
    rwa [ite_eq_left (And.intro hx hy)] at le
  rw [double_eq _ _ _ (scaled_unit u hr) (scaled_unit u hs), scaled_mass u] at lb
  linarith only [lb, abs_pos.mpr (bad_ne_zero hx), scaled_far u hr hs diff]

theorem defect_disjoint (hr : r ∈ R f p q) (hs : s ∈ R f p q)
    (diff : r+s ∉ constantChars (H f p q)) (x : V) (hx : H f p q x ≠ 0) :
    bad f r x → ¬ bad f s x := fun a b =>
  scaled_disjoint u hr hs diff x ((scaled_bad u hr x).mpr ⟨hx, a⟩)
    ((scaled_bad u hs x).mpr ⟨hx, b⟩)

/-- Distinct groups give disjoint subsets of mass one eighth inside total
mass three quarters. Choose one representative of each nonempty group. -/
theorem group_bound : ((R f p q).image (group f p q)).card ≤ 6 := by
  let T := (R f p q).image (group f p q)
  have hit : ∀ A : T, ∃ r ∈ R f p q, group f p q r = A.val :=
    fun A => mem_image.mp A.property
  choose rep inside label using hit
  have diff {A B : T} (ne : A ≠ B) : rep A + rep B ∉ constantChars (H f p q) := by
    intro same
    apply ne
    exact Subtype.ext ((label A).symm.trans ((group_eq same).trans (label B)))
  let g := scaled f p q
  have cap : (∑ A : T, ∑ x, if bad g (rep A) x then |g x| else 0) ≤ mass g := by
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    by_cases any : ∃ A : T, bad g (rep A) x
    · obtain ⟨A, ha⟩ := any
      rw [sum_eq_single_of_mem A (mem_univ _), ite_eq_left ha]
      intro B _ ne
      exact ite_eq_right fun hb =>
        scaled_disjoint u (inside B) (inside A) (diff ne) x hb ha
    · rw [sum_eq_zero (fun A _ => ite_eq_right fun h => any ⟨A, h⟩)]
      exact abs_nonneg _
  have each (A : T) : (∑ x, if bad g (rep A) x then |g x| else 0) = 1/4 :=
    scaled_bad_mass u (inside A)
  simp_rw [each] at cap
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    show mass g = 3/2 from scaled_mass u] at cap
  have hi : (T.card : ℚ) ≤ 6 := by linarith only [cap]
  exact_mod_cast hi

/-- If all original half-distance classes are singletons on R, the two
removed frequencies and at most six others exhaust the spectrum. -/
theorem spectrum_bound
    (separate : ∀ r ∈ R f p q, ∀ s ∈ R f p q, r ≠ s → dist f r s ≠ 1/2) :
    (S f).card ≤ 8 := by
  have inj : Set.InjOn (group f p q) (R f p q : Set (Module.Dual F V)) := by
    intro r hr s hs eq
    by_contra ne
    have sm : s ∈ group f p q r := eq.symm ▸ group_self hs
    exact separate r hr s hs ne (same_half u hr hs ne (mem_group.mp sm).2)
  have b := group_bound u
  rw [card_image_iff.mpr inj] at b
  have ne : q ≠ p := by
    intro e
    have h := u.distance
    rw [e, dist_self _ _ (unit u u.hp)] at h
    norm_num at h
  rw [R, card_erase_of_mem (mem_erase.mpr ⟨ne, u.hq⟩), card_erase_of_mem u.hp] at b
  omega

end BinaryWalsh.Slice

#print axioms BinaryWalsh.Slice.S
#print axioms BinaryWalsh.Slice.R
#print axioms BinaryWalsh.Slice.H
#print axioms BinaryWalsh.Slice.group
#print axioms BinaryWalsh.Slice.Data
#print axioms BinaryWalsh.Slice.mem_S
#print axioms BinaryWalsh.Slice.mem_R
#print axioms BinaryWalsh.Slice.mem_group
#print axioms BinaryWalsh.Slice.group_self
#print axioms BinaryWalsh.Slice.group_eq
#print axioms BinaryWalsh.Slice.slice_mass
#print axioms BinaryWalsh.Slice.slice_shift
#print axioms BinaryWalsh.Slice.slice_coeff
#print axioms BinaryWalsh.Slice.slice_disjoint
#print axioms BinaryWalsh.Slice.slice_support
#print axioms BinaryWalsh.Slice.group_count
#print axioms BinaryWalsh.Slice.same_iff
#print axioms BinaryWalsh.Slice.defect_mass
#print axioms BinaryWalsh.Slice.same_half
#print axioms BinaryWalsh.Slice.defect_disjoint
#print axioms BinaryWalsh.Slice.group_bound
#print axioms BinaryWalsh.Slice.spectrum_bound
