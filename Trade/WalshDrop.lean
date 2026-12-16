import Trade.WalshBasic

/-! Hyperplane restrictions and periodic descent for the binary Walsh transform. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V]

theorem chi_eq_iff (p : Module.Dual F V) (x y : V) :
    chi p x = chi p y ↔ p x = p y := by
  rcases bit (p x) with hx | hx <;> rcases bit (p y) with hy | hy <;>
    simp [chi, hx, hy] <;> norm_num

theorem extend_ker (p : Module.Dual F V) (q : Module.Dual F (LinearMap.ker p)) :
    ∃ r : Module.Dual F V, ∀ y : LinearMap.ker p, r y = q y := by
  obtain ⟨r, hr⟩ := LinearMap.exists_extend q
  exact ⟨r, fun y => LinearMap.congr_fun hr y⟩

variable [Fintype V]

theorem ker_card_lt (p : Module.Dual F V) (hp : p ≠ 0) :
    Fintype.card (LinearMap.ker p) < Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_apply_one hp
  exact Fintype.card_subtype_lt (p := fun x => x ∈ LinearMap.ker p) (x := v)
    (by simp [LinearMap.mem_ker, hv])

theorem sum_translate_kernel (h : V → ℚ) (p : Module.Dual F V) (x₀ : V)
    (hs : ∀ x, h x ≠ 0 → chi p x = chi p x₀) :
    (∑ y : LinearMap.ker p, h ((y : V) + x₀)) = ∑ x, h x := by
  have hz : (∑ y : {x : V // x ∉ LinearMap.ker p}, h ((y : V) + x₀)) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra hn
    have he := (chi_eq_iff p _ _).mp (hs _ hn)
    exact y.property (LinearMap.mem_ker.mpr (by simpa [map_add] using he))
  have e := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ LinearMap.ker p)
    (fun x => h (x + x₀))
  rw [hz, add_zero] at e
  exact e.trans (Equiv.sum_comp (Equiv.addRight x₀) h)

theorem translate_kernel (f : V → ℚ) (p : Module.Dual F V) (x₀ : V)
    (hs : ∀ x, f x ≠ 0 → chi p x = chi p x₀) :
    mass (fun y : LinearMap.ker p => f ((y : V) + x₀)) = mass f ∧
    ∀ c, Grid f c → Grid (fun y : LinearMap.ker p => f ((y : V) + x₀)) c := by
  constructor
  · exact sum_translate_kernel (fun x => |f x|) p x₀
      (fun x hx => hs x (fun he => hx (by simp [he])))
  intro c hc q
  obtain ⟨r, hr⟩ := extend_ker p q
  have he : W (fun y : LinearMap.ker p => f ((y : V) + x₀)) q = W f r * chi r x₀ := by
    unfold W
    rw [← sum_translate_kernel (fun x => f x * chi r x) p x₀
      (fun x hx => hs x (left_ne_zero_of_mul hx)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hq : chi r y = chi q y := by simp [chi, hr y]
    rw [chi_add_right, hq, mul_assoc, mul_assoc, chi_sq, mul_one]
  obtain ⟨z, hz⟩ := hc r
  by_cases ha : r x₀ = 0
  · exact ⟨z, by simp [he, hz, chi, ha]⟩
  exact ⟨-z, by simp [he, hz, chi, ha]⟩

theorem support_drop (f : V → ℚ) (p : Module.Dual F V) (hp : p ≠ 0) (x₀ : V)
    (hs : ∀ x, f x ≠ 0 → chi p x = chi p x₀) :
    Fintype.card (LinearMap.ker p) < Fintype.card V ∧
    ∃ g : LinearMap.ker p → ℚ, mass g = mass f ∧ ∀ c, Grid f c → Grid g c :=
  ⟨ker_card_lt p hp, _, translate_kernel f p x₀ hs⟩

theorem sum_ker_pair (p : Module.Dual F V) (v : V) (hv : p v = 1) (h : V → ℚ) :
    (∑ y : LinearMap.ker p, (h y + h ((y : V) + v))) = ∑ x, h x := by
  let e : LinearMap.ker p ≃ {x : V // x ∉ LinearMap.ker p} :=
    { toFun := fun y => ⟨(y : V) + v, by
        have hy : p y = 0 := y.property
        simp [LinearMap.mem_ker, map_add, hy, hv]⟩
      invFun := fun z => ⟨(z : V) + v, by
        have hz : p z = 1 := (bit (p z)).resolve_left z.property
        rw [LinearMap.mem_ker, map_add, hz, hv]
        decide⟩
      left_inv := fun y => Subtype.ext (by
        change (y : V) + v + v = (y : V)
        rw [add_assoc, add_self, add_zero])
      right_inv := fun z => Subtype.ext (by
        change (z : V) + v + v = (z : V)
        rw [add_assoc, add_self, add_zero]) }
  rw [Finset.sum_add_distrib]
  have he : (∑ y : LinearMap.ker p, h ((y : V) + v)) =
      ∑ z : {x : V // x ∉ LinearMap.ker p}, h z := Equiv.sum_comp e (fun z => h z)
  rw [he]
  exact Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ LinearMap.ker p) h

omit [Fintype V] in
theorem extend_ker_vanish (p : Module.Dual F V) (v : V) (hv : p v = 1)
    (q : Module.Dual F (LinearMap.ker p)) :
    ∃ r : Module.Dual F V, r v = 0 ∧ ∀ y : LinearMap.ker p, r y = q y := by
  obtain ⟨s, hs⟩ := extend_ker p q
  refine ⟨s - s v • p, by simp [hv], fun y => ?_⟩
  have hy : p y = 0 := y.property
  simp [hy, hs y]

theorem periodic_kernel (f : V → ℚ) (p : Module.Dual F V) (v : V) (hv : p v = 1)
    (hs : ∀ x, f (x + v) = f x) :
    mass (fun y : LinearMap.ker p => 2 * f y) = mass f ∧
    ∀ c, Grid f c → Grid (fun y : LinearMap.ker p => 2 * f y) c := by
  constructor
  · unfold mass
    rw [← sum_ker_pair p v hv (fun x => |f x|)]
    simp only [abs_mul, abs_two, hs, ← two_mul]
  intro c hc q
  obtain ⟨r, hr, he⟩ := extend_ker_vanish p v hv q
  have hw : W (fun y : LinearMap.ker p => 2 * f y) q = W f r := by
    unfold W
    rw [← sum_ker_pair p v hv (fun x => f x * chi r x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hq : chi r y = chi q y := by simp [chi, he y]
    have h1 : chi r v = 1 := by simp [chi, hr]
    rw [hs, chi_add_right, hq, h1, mul_one, mul_assoc, two_mul]
  rw [hw]
  exact hc r

variable [Fintype (Module.Dual F V)]

theorem spectrum_period (f : V → ℚ) (v : V) (q : Module.Dual F V)
    (hs : ∀ s, W f s ≠ 0 → chi s v = chi q v) (x : V) :
    f (x + v) = f x * chi q v := by
  apply mul_left_cancel₀ (show (Fintype.card V : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [← mul_assoc, ← inverse, ← inverse, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hz : W f s = 0
  · simp [hz]
  rw [chi_add_right, hs s hz, mul_assoc]

theorem period_drop (f : V → ℚ) (v : V) (hv : v ≠ 0) (q : Module.Dual F V)
    (hs : ∀ s, W f s ≠ 0 → chi s v = chi q v) :
    ∃ p : Module.Dual F V, p v = 1 ∧ Fintype.card (LinearMap.ker p) < Fintype.card V ∧
    ∃ g : LinearMap.ker p → ℚ, mass g = mass f ∧ ∀ c, Grid f c → Grid g c := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one F hv
  have hne : p ≠ 0 := by
    intro he
    simp [he] at hp
  let h := fun x => f x * chi q x
  have hper : ∀ x, h (x + v) = h x := by
    intro x
    unfold h
    rw [spectrum_period f v q hs x, chi_add_right, mul_mul_mul_comm, chi_sq, mul_one]
  obtain ⟨hm, hg⟩ := periodic_kernel h p v hp hper
  refine ⟨p, hp, ker_card_lt p hne, _, hm.trans ?_, fun c hc => hg c ?_⟩
  · simp [mass, h, abs_mul, abs_chi]
  intro s
  unfold h
  rw [W_mul_chi]
  exact hc _

end BinaryWalsh
#print axioms BinaryWalsh.chi_eq_iff
#print axioms BinaryWalsh.extend_ker
#print axioms BinaryWalsh.ker_card_lt
#print axioms BinaryWalsh.sum_translate_kernel
#print axioms BinaryWalsh.translate_kernel
#print axioms BinaryWalsh.support_drop
#print axioms BinaryWalsh.sum_ker_pair
#print axioms BinaryWalsh.extend_ker_vanish
#print axioms BinaryWalsh.periodic_kernel
#print axioms BinaryWalsh.spectrum_period
#print axioms BinaryWalsh.period_drop
