import Trade.WalshBasic

/-!
# Defect masses for corrected Walsh characters

On a point of nonzero mass, a defect is the event that a corrected
character has the opposite sign to f. Expanding the product of two
or three defect indicators gives the pair and triple identities.
-/
noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

def dist (f : V → ℚ) (p q : Module.Dual F V) : ℚ :=
  (mass f - W f p * W f q * W (fun x => |f x|) (p + q)) / 2

def bad (f : V → ℚ) (p : Module.Dual F V) (x : V) : Prop :=
  f x * W f p * chi p x < 0

def double (f : V → ℚ) (p q : Module.Dual F V) : ℚ :=
  ∑ x, if bad f p x ∧ bad f q x then |f x| else 0

def triple (f : V → ℚ) (p q r : Module.Dual F V) : ℚ :=
  ∑ x, if bad f p x ∧ bad f q x ∧ bad f r x then |f x| else 0

theorem double_nonneg (f : V → ℚ) (p q : Module.Dual F V) : 0 ≤ double f p q := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem triple_nonneg (f : V → ℚ) (p q r : Module.Dual F V) : 0 ≤ triple f p q r := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem defect_pair_point (a b c : ℚ) (hb : |b| = 1) (hc : |c| = 1) :
    4 * (if a * b < 0 ∧ a * c < 0 then |a| else 0) =
      |a| - a * b - a * c + |a| * b * c := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hb with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hc with rfl | rfl <;>
      simp [abs_of_neg h, h, h.not_gt]
    ring
  · simp
  · rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hb with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hc with rfl | rfl <;>
      simp [abs_of_pos h, h, h.not_gt]
    ring

theorem defect_triple_point (a b c d : ℚ) (hb : |b| = 1) (hc : |c| = 1) (hd : |d| = 1) :
    8 * (if a * b < 0 ∧ a * c < 0 ∧ a * d < 0 then |a| else 0) =
      |a| - a * b - a * c - a * d +
        |a| * b * c + |a| * b * d + |a| * c * d - a * b * c * d := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hb with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hc with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hd with rfl | rfl <;>
      simp [abs_of_neg h, h, h.not_gt]
    ring
  · simp
  · rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hb with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hc with rfl | rfl <;>
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hd with rfl | rfl <;>
      simp [abs_of_pos h, h, h.not_gt]
    ring

theorem corrected_abs (f : V → ℚ) (p : Module.Dual F V) (hp : |W f p| = 1) (x : V) :
    |W f p * chi p x| = 1 := by
  rw [abs_mul, abs_chi, hp, mul_one]

theorem corrected_one (f : V → ℚ) (p : Module.Dual F V) (hp : |W f p| = 1) :
    (∑ x, f x * (W f p * chi p x)) = 1 := by
  calc
    _ = W f p * W f p := by
      rw [show W f p * W f p = W f p * ∑ x, f x * chi p x from rfl, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hp with h | h <;> simp [h]

theorem corrected_two (f : V → ℚ) (p q : Module.Dual F V) :
    (∑ x, |f x| * (W f p * chi p x) * (W f q * chi q x)) = mass f - 2 * dist f p q := by
  calc
    _ = W f p * W f q * W (fun x => |f x|) (p + q) := by
      rw [show W (fun x => |f x|) (p + q) = ∑ x, |f x| * chi (p + q) x from rfl, mul_sum]
      exact sum_congr rfl fun x _ => by rw [chi_add]; ring
    _ = _ := by unfold dist; ring

theorem corrected_three (f : V → ℚ) (p q r : Module.Dual F V) :
    (∑ x, f x * (W f p * chi p x) * (W f q * chi q x) * (W f r * chi r x)) =
    W f p * W f q * W f r * W f (p + q + r) := by
  rw [show W f (p + q + r) = ∑ x, f x * chi (p + q + r) x from rfl, mul_sum]
  exact sum_congr rfl fun x _ => by rw [chi_add, chi_add]; ring

theorem double_eq (f : V → ℚ) (p q : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) :
    double f p q = (mass f - 1 - dist f p q) / 2 := by
  have h := congrArg (fun g : V → ℚ => ∑ x, g x) (funext fun x =>
    defect_pair_point (f x) _ _ (corrected_abs f p hp x) (corrected_abs f q hq x))
  simp only [sum_add_distrib, sum_sub_distrib, corrected_one f p hp, corrected_one f q hq,
    corrected_two, ← mul_sum] at h
  rw [← mass] at h
  unfold double bad
  simp only [mul_assoc] at h ⊢
  linarith

theorem triple_eq (f : V → ℚ) (p q r : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) (hr : |W f r| = 1) :
    triple f p q r = (mass f - 1) / 2 - (dist f p q + dist f p r + dist f q r) / 4 +
      (1 - W f p * W f q * W f r * W f (p + q + r)) / 8 := by
  have h := congrArg (fun g : V → ℚ => ∑ x, g x) (funext fun x =>
    defect_triple_point (f x) _ _ _ (corrected_abs f p hp x) (corrected_abs f q hq x)
      (corrected_abs f r hr x))
  simp only [sum_add_distrib, sum_sub_distrib, corrected_one f p hp, corrected_one f q hq,
    corrected_one f r hr, corrected_two, corrected_three, ← mul_sum] at h
  rw [← mass] at h
  unfold triple bad
  simp only [mul_assoc] at h ⊢
  linarith

theorem dist_eq (f : V → ℚ) (p q : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) :
    dist f p q = ∑ x, if W f p * chi p x ≠ W f q * chi q x then |f x| else 0 := by
  have h : 2 * dist f p q =
      ∑ x, (|f x| - |f x| * (W f p * chi p x) * (W f q * chi q x)) := by
    rw [sum_sub_distrib, corrected_two, ← mass]
    ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
  rw [h, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (corrected_abs f p hp x) with ep | ep <;>
    rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp (corrected_abs f q hq x) with eq | eq <;>
    norm_num [ep, eq] <;> ring

theorem dist_symm (f : V → ℚ) (p q : Module.Dual F V) : dist f p q = dist f q p := by
  unfold dist
  rw [add_comm p q, mul_comm (W f p) (W f q)]

theorem dist_self (f : V → ℚ) (p : Module.Dual F V) (hp : |W f p| = 1) :
    dist f p p = 0 := by
  simp [dist_eq f p p hp hp]

theorem dist_nonneg (f : V → ℚ) (p q : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) : 0 ≤ dist f p q := by
  rw [dist_eq f p q hp hq]
  refine sum_nonneg fun x _ => ?_
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem dist_le_mass_sub_one (f : V → ℚ) (p q : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) : dist f p q ≤ mass f - 1 := by
  have h := double_nonneg f p q
  rw [double_eq f p q hp hq] at h
  linarith

theorem bad_mass (f : V → ℚ) (p : Module.Dual F V) (hp : |W f p| = 1) :
    (∑ x, if bad f p x then |f x| else 0) = (mass f - 1) / 2 := by
  simpa [double, dist_self f p hp] using double_eq f p p hp hp

theorem bad_ne_zero {f : V → ℚ} {p : Module.Dual F V} {x : V} (h : bad f p x) :
    f x ≠ 0 := by
  intro hz
  simp [bad, hz] at h

theorem exists_bad_pair {f : V → ℚ} {p q : Module.Dual F V} (hd : 0 < double f p q) :
    ∃ x, bad f p x ∧ bad f q x := by
  by_contra h
  apply hd.ne'
  refine sum_eq_zero fun x _ => ?_
  exact ite_eq_right (fun hx => h ⟨x, hx⟩)

end BinaryWalsh
#print axioms BinaryWalsh.dist
#print axioms BinaryWalsh.bad
#print axioms BinaryWalsh.double
#print axioms BinaryWalsh.triple
#print axioms BinaryWalsh.double_nonneg
#print axioms BinaryWalsh.triple_nonneg
#print axioms BinaryWalsh.defect_pair_point
#print axioms BinaryWalsh.defect_triple_point
#print axioms BinaryWalsh.corrected_abs
#print axioms BinaryWalsh.corrected_one
#print axioms BinaryWalsh.corrected_two
#print axioms BinaryWalsh.corrected_three
#print axioms BinaryWalsh.double_eq
#print axioms BinaryWalsh.triple_eq
#print axioms BinaryWalsh.dist_eq
#print axioms BinaryWalsh.dist_symm
#print axioms BinaryWalsh.dist_self
#print axioms BinaryWalsh.dist_nonneg
#print axioms BinaryWalsh.dist_le_mass_sub_one
#print axioms BinaryWalsh.bad_mass
#print axioms BinaryWalsh.bad_ne_zero
#print axioms BinaryWalsh.exists_bad_pair
