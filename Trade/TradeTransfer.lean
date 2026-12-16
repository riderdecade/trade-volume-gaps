import Trade.BinaryPush

/-! Transfer from a pair of block multiplicity functions to the integral
Walsh grid. The final volume statement is conditional on the grid gap. -/

noncomputable section
open scoped Classical
namespace BinaryWalsh

open Collision NatOps

variable {I : Type} [Fintype I] (a b : (I → Bool) → ℕ) (t : ℕ)

/-- The labels belonging to the block encoded by its indicator x. -/
def labels (x : I → Bool) : Finset I := Finset.univ.filter fun i => x i = true

/-- Count all copies of blocks containing the prescribed label set. -/
def containsCount (E : Finset I) : ℕ := ∑ x ∈ Finset.univ.filter (fun x => E ⊆ labels x), a x

/-- A [t]-trade allows repetitions on either side but no common block. -/
def IsTrade : Prop :=
  (∀ x, a x = 0 ∨ b x = 0) ∧
  ∀ E : Finset I, E.card ≤ t → containsCount a E = containsCount b E

theorem trade_balance (h : IsTrade a b t) : ∑ x, a x = ∑ x, b x := by
  simpa [containsCount] using h.2 ∅ (Nat.zero_le _)

/-- The natural-valued test law associated to the block multiplicities. -/
def blockLaw : ((I → Bool) → ℕ) →+ ℕ where
  toFun g := ∑ x, g x * a x
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

theorem blockLaw_supported : Supported (blockLaw a) Finset.univ := by
  simp [Supported, blockLaw, miss]

theorem blockLaw_delta (x : I → Bool) : blockLaw a (delta x) = a x := by
  simp [blockLaw, delta, ite_mul]

theorem blockLaw_one : blockLaw a 1 = ∑ x, a x := by
  simp [blockLaw]

theorem blockLaw_positive (E : Finset I) :
    blockLaw a (Trade.positiveCylinder (fun i x => x i) E) = containsCount a E := by
  rw [Trade.expand_positive _ _ (blockLaw_supported a)]
  simp only [blockLaw_delta, containsCount]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp [labels, Finset.subset_iff]

theorem trade_laws (h : IsTrade a b t) :
    Disjoint (positiveSupport (blockLaw a) Finset.univ)
      (positiveSupport (blockLaw b) Finset.univ) ∧
    Trade.AgreesOnPositive (fun i x => x i) (blockLaw a) (blockLaw b) t := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    have ha := (mem_positiveSupport _ (blockLaw_supported a) x).mp hx
    have hb := (mem_positiveSupport _ (blockLaw_supported b) x).mp hy
    rw [blockLaw_delta] at ha hb
    exact (h.1 x).elim ha.ne' hb.ne'
  · intro E hE
    rw [blockLaw_positive, blockLaw_positive]
    exact h.2 E hE

/-- Multiplicities enter linearly. The volume is the total on the first side. -/
theorem trade_grid (h : IsTrade a b t) :
    ∃ f : (I → F) → ℚ, Grid f 1 ∧ mass f = ((∑ x, a x : ℕ) : ℚ) / 2^t := by
  obtain ⟨disj, agree⟩ := trade_laws a b t h
  have sep : Separates (fun (i : I) (x : I → Bool) => x i) := fun _ _ same => funext same
  refine ⟨_, pushTrade_grid _ _ _ (blockLaw_supported a) (blockLaw_supported b) agree, ?_⟩
  rw [pushTrade_mass_disjoint _ _ _ sep (blockLaw_supported a) (blockLaw_supported b) disj agree,
    blockLaw_one]

/-- Clearing denominators forces the spectral exponent to be at most t. -/
theorem volume_of_ratio {V t j : ℕ} (eq : (V : ℚ) / 2^t = 2 - (1/2 : ℚ)^j) :
    ∃ i ≤ t, V + 2^i = 2^(t+1) := by
  have nz (n : ℕ) : (2 : ℚ)^n ≠ 0 := pow_ne_zero n (by decide)
  have rat : (V : ℚ) * 2^j + 2^t = 2^(t+1) * 2^j := by
    rw [div_pow, one_pow] at eq
    rw [(div_eq_iff (nz t)).mp eq, mul_right_comm, sub_mul, div_mul_cancel₀ _ (nz j),
      pow_succ]
    ring
  have whole : V * 2^j + 2^t = 2^(t+1) * 2^j := by exact_mod_cast rat
  have dvd : 2^j ∣ (2^t : ℕ) := by
    refine ⟨2^(t+1) - V, ?_⟩
    rw [mul_comm, Nat.sub_mul, ← whole, Nat.add_sub_cancel_left]
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (Nat.pow_pos (by decide)) dvd)
  refine ⟨t-j, Nat.sub_le _ _, Nat.eq_of_mul_eq_mul_right
    (Nat.pow_pos (by decide : 0 < 2) (n := j)) ?_⟩
  rwa [Nat.add_mul, ← pow_add, Nat.sub_add_cancel le]

/-- Apply a grid gap only on the binary space indexed by the given labels. -/
theorem trade_gap_of_grid_gap (h : IsTrade a b t)
    (pos : 0 < ∑ x, a x) (small : ∑ x, a x < 2^(t+1))
    (gap : ∀ f : (I → F) → ℚ, Grid f 1 → 0 < mass f → mass f < 2 →
      ∃ j : ℕ, mass f = 2 - (1/2 : ℚ)^j) :
    ∃ i ≤ t, (∑ x, a x) + 2^i = 2^(t+1) := by
  obtain ⟨f, grid, eq⟩ := trade_grid a b t h
  have hp : 0 < (2 : ℚ)^t := pow_pos (by decide) _
  have lo : 0 < mass f := by rw [eq]; exact div_pos (Nat.cast_pos.mpr pos) hp
  have hi : mass f < 2 := by
    rw [eq, div_lt_iff₀ hp, ← pow_succ']
    exact_mod_cast small
  obtain ⟨_, hj⟩ := gap f grid lo hi
  exact volume_of_ratio (eq.symm.trans hj)

end BinaryWalsh

#print axioms BinaryWalsh.labels
#print axioms BinaryWalsh.containsCount
#print axioms BinaryWalsh.IsTrade
#print axioms BinaryWalsh.trade_balance
#print axioms BinaryWalsh.blockLaw
#print axioms BinaryWalsh.blockLaw_supported
#print axioms BinaryWalsh.blockLaw_delta
#print axioms BinaryWalsh.blockLaw_one
#print axioms BinaryWalsh.blockLaw_positive
#print axioms BinaryWalsh.trade_laws
#print axioms BinaryWalsh.trade_grid
#print axioms BinaryWalsh.volume_of_ratio
#print axioms BinaryWalsh.trade_gap_of_grid_gap
