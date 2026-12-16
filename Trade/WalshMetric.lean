import Trade.WalshCut
import Trade.WalshSaturation
import Trade.WalshMoments

/-! Rigidity of a pair at distance one half. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem dist_difference (f : V → ℚ) (p q r : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) :
    dist f q r - dist f p r =
      W f p * W f r * W (fun x => |mask f (p + q) (W f p * W f q) x|) (p + r) := by
  have ha : |W f p * W f q| = 1 := by rw [abs_mul, hp, hq, one_mul]
  have h := W_mask (fun x => |f x|) (p + q) ha (p + r)
  have hd : p + r + (p + q) = q + r := by
    rw [add_add_add_comm, add_self, zero_add, add_comm]
  rw [← mask_abs, hd] at h
  have hs : W f p * W f p = 1 := by rw [← abs_mul_abs_self, hp, mul_one]
  unfold dist
  linarith only [congrArg (fun t => W f p * W f r * t) h,
    congrArg (fun t => t * W f q * W f r * W (fun x => |f x|) (q + r)) hs]

variable [Fintype (Module.Dual F V)]

theorem equidistant (f : V → ℚ) (g : Grid f 1) (p q r : Module.Dual F V)
    (hp : |W f p| = 1) (hq : |W f q| = 1) (hr : |W f r| = 1)
    (eq : dist f p q = 1 / 2) (pl : 1 / 2 ≤ dist f p r) (pu : dist f p r < 1)
    (ql : 1 / 2 ≤ dist f q r) (qu : dist f q r < 1) : dist f p r = dist f q r := by
  let h := mask f (p + q) (W f p * W f q)
  have ha : |W f p * W f q| = 1 := by rw [abs_mul, hp, hq, one_mul]
  have hm : mass h = 1 / 2 := by
    unfold h
    unfold dist at eq
    linarith only [mass_mask f (p + q) ha, eq]
  have hc : (0 : ℚ) < 1 / 2 := by norm_num
  have hg := grid_abs h hc hm (cut_grid f (p + q) ha g)
  have hm' : mass (fun x => |h x|) = 1 / 2 := by simpa [mass] using hm
  have he : |dist f q r - dist f p r| = |W (fun x => |h x|) (p + r)| := by
    rw [dist_difference f p q r hp hq, abs_mul, abs_mul, hp, hr, one_mul, one_mul]
  by_cases hz : W (fun x => |h x|) (p + r) = 0
  · rw [hz, abs_zero] at he
    exact (sub_eq_zero.mp (abs_eq_zero.mp he)).symm
  rw [grid_saturated _ hc hm' hg hz, hm'] at he
  have hl : |dist f q r - dist f p r| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith only [pu, ql], by linarith only [qu, pl]⟩
  exact (hl.ne he).elim

/-- On the nonzero spectrum, identify distinct frequencies at distance one half. -/
theorem half_equivalence (f : V → ℚ) (g : Grid f 1)
    (hu : ∀ p, W f p ≠ 0 → |W f p| = 1)
    (hb : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q →
      1 / 2 ≤ dist f p q ∧ dist f p q < 1) :
    Equivalence (fun p q : {s // W f s ≠ 0} => p = q ∨ dist f p q = 1 / 2) := by
  refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
  · intro p q hpq
    rcases hpq with h | h
    · exact Or.inl h.symm
    exact Or.inr ((dist_symm f q p).trans h)
  intro p q r hpq hqr
  rcases hpq with rfl | hpq
  · exact hqr
  rcases hqr with rfl | hqr
  · exact Or.inr hpq
  by_cases he : p = r
  · exact Or.inl he
  by_cases he' : q = r
  · subst r
    exact Or.inr hpq
  obtain ⟨pl, pu⟩ := hb p r p.property r.property (fun e => he (Subtype.ext e))
  obtain ⟨ql, qu⟩ := hb q r q.property r.property (fun e => he' (Subtype.ext e))
  have hd := equidistant f g p q r (hu p p.property) (hu q q.property) (hu r r.property)
    hpq pl pu ql qu
  exact Or.inr (hd.trans hqr)

def halfSetoid (f : V → ℚ) (g : Grid f 1)
    (hu : ∀ p, W f p ≠ 0 → |W f p| = 1)
    (hb : ∀ p q, W f p ≠ 0 → W f q ≠ 0 → p ≠ q →
      1 / 2 ≤ dist f p q ∧ dist f p q < 1) : Setoid {p // W f p ≠ 0} where
  r p q := p = q ∨ dist f p q = 1 / 2
  iseqv := half_equivalence f g hu hb

end BinaryWalsh
#print axioms BinaryWalsh.dist_difference
#print axioms BinaryWalsh.equidistant
#print axioms BinaryWalsh.half_equivalence
#print axioms BinaryWalsh.halfSetoid
