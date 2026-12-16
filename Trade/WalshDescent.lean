import Trade.WalshCut
import Trade.WalshDrop

/-! A counterexample of least cardinality has no period or affine concentration.
Every nonzero signed halfspace with mass below one then has discrete mass. -/
noncomputable section
open scoped Classical
namespace BinaryWalsh

def Gap (n : ℚ) : Prop := ∃ j : ℕ, n = 2 - (1/2 : ℚ)^j

def SolvedBelow (n : ℕ) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module F U] [Fintype U], Fintype.card U < n →
    ∀ h : U → ℚ, Grid h 1 → 0 < mass h → mass h < 2 → Gap (mass h)

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

@[instance_reducible] def finiteDual (V : Type) [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype (Module.Dual F V) :=
  Fintype.ofInjective (fun p : Module.Dual F V => (p : V → F))
    (fun _ _ e => LinearMap.ext fun x => congrFun e x)

structure Obstruction (f : V → ℚ) : Prop where
  grid : Grid f 1
  pos : 0 < mass f
  lt : mass f < 2
  fail : ¬ Gap (mass f)
  spans : ∀ (p : Module.Dual F V), p ≠ 0 → ∀ x₀ : V, ∃ x, f x ≠ 0 ∧ chi p x ≠ chi p x₀
  dual : ∀ v : V, v ≠ 0 → ∀ q, ∃ p, W f p ≠ 0 ∧ chi p v ≠ chi q v
  cuts : ∀ (p : Module.Dual F V), p ≠ 0 → ∀ a : ℚ, |a| = 1 →
    mass (mask f p a) < 1 → ∃ j : ℕ, mass (mask f p a) = 1 - (1/2 : ℚ)^(j+1)

omit [AddCommGroup V] [Module F V] in
theorem mass_pos_iff (f : V → ℚ) : 0 < mass f ↔ f ≠ 0 := by
  constructor
  · intro h e
    simp [mass, e] at h
  · intro h
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    exact lt_of_lt_of_le (abs_pos.mpr hx)
      (Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg (f y))
        (Finset.mem_univ x))

theorem mask_nonzero {f : V → ℚ} {p : Module.Dual F V}
    (span : ∀ x₀ : V, ∃ x, f x ≠ 0 ∧ chi p x ≠ chi p x₀)
    (hf : 0 < mass f) (a : ℚ) : mask f p a ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ((mass_pos_iff f).mp hf)
  by_cases h : chi p x = a
  · obtain ⟨y,hy,ne⟩ := span x
    apply Function.ne_iff.mpr
    exact ⟨y, by simpa [mask, ← h, ne] using hy⟩
  · exact Function.ne_iff.mpr ⟨x, by simpa [mask, h] using hx⟩

theorem cut_levels (f : V → ℚ) (prev : SolvedBelow (Fintype.card V))
    (grid : Grid f 1) (p : Module.Dual F V) (hp : p ≠ 0)
    (a : ℚ) (ha : |a| = 1) (ne : mask f p a ≠ 0) (lt : mass (mask f p a) < 1) :
    ∃ j : ℕ, mass (mask f p a) = 1 - (1/2 : ℚ)^(j+1) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  let h := fun y => 2 * mask f p a y
  have fixed (y : V) (hy : h y ≠ 0) : chi p y = chi p x := by
    have yn : mask f p a y ≠ 0 := fun e => hy (by simp [h,e])
    exact (mask_side ha y yn).trans (mask_side ha x hx).symm
  obtain ⟨small,u,mu,gu⟩ := support_drop h p hp x fixed
  have mass_eq : mass u = 2 * mass (mask f p a) := mu.trans (double_mass _)
  have pos := (mass_pos_iff _).mpr ne
  obtain ⟨j,eq⟩ := prev _ small u (gu 1 (double_grid _ (cut_grid f p ha grid)))
    (by linarith) (by linarith)
  exact ⟨j, by rw [pow_succ]; linarith⟩

theorem reduction (f : V → ℚ) (prev : SolvedBelow (Fintype.card V))
    (g : Grid f 1) (h : 0 < mass f) (l : mass f < 2) (bad : ¬ Gap (mass f)) :
    Obstruction f := by
  have spans (p : Module.Dual F V) (hp : p ≠ 0) (x₀ : V) :
      ∃ x, f x ≠ 0 ∧ chi p x ≠ chi p x₀ := by
    by_contra! e
    obtain ⟨small,u,mu,gu⟩ := support_drop f p hp x₀ e
    exact bad (mu ▸ prev _ small u (gu 1 g) (mu.symm ▸ h) (mu.symm ▸ l))
  refine ⟨g,h,l,bad,spans,?_,?_⟩
  · intro v hv q
    by_contra! e
    let _ := finiteDual V
    obtain ⟨p,_,small,u,mu,gu⟩ := period_drop f v hv q e
    exact bad (mu ▸ prev _ small u (gu 1 g) (mu.symm ▸ h) (mu.symm ▸ l))
  · intro p hp a ha lt
    exact cut_levels f prev g p hp a ha (mask_nonzero (spans p hp) h a) lt

theorem grid_gap_of_no_obstruction
    (rule : ∀ (U : Type) [AddCommGroup U] [Module F U] [Fintype U],
      ∀ h : U → ℚ, Obstruction h → False) (f : V → ℚ)
    (g : Grid f 1) (h : 0 < mass f) (l : mass f < 2) : Gap (mass f) := by
  have alln (n : ℕ) : SolvedBelow n := by
    induction n with
    | zero => intro U _ _ _ small; omega
    | succ n ih =>
      intro U _ _ _ small u ug uh ul
      have prev : SolvedBelow (Fintype.card U) :=
        fun X _ _ _ sx => ih X (lt_of_lt_of_le sx (Nat.le_of_lt_succ small))
      by_contra fail
      exact rule U u (reduction u prev ug uh ul fail)
  exact alln (Fintype.card V + 1) V (Nat.lt_succ_self _) f g h l

end BinaryWalsh
#print axioms BinaryWalsh.finiteDual
#print axioms BinaryWalsh.Gap
#print axioms BinaryWalsh.SolvedBelow
#print axioms BinaryWalsh.Obstruction
#print axioms BinaryWalsh.mass_pos_iff
#print axioms BinaryWalsh.mask_nonzero
#print axioms BinaryWalsh.cut_levels
#print axioms BinaryWalsh.reduction
#print axioms BinaryWalsh.grid_gap_of_no_obstruction
