import Trade.FixedTrade

/-! Realizing every candidate volume on a finite ground set. A block chooses
one label on each binary axis plus a common set of padding labels. The two
choices of parity share i axes, so exactly 2^i blocks cancel on each side. -/

noncomputable section
open scoped Classical
open Finset

namespace BinaryWalsh
namespace TradeConstruction

abbrev Axis (i n : ℕ) := Fin i ⊕ Fin n
abbrev Ground (i n c : ℕ) := (Axis i n × Option Bool) ⊕ Fin c

-- Use the same equality decision as the abstract ground set in containsCount.
local instance (i n c : ℕ) : DecidableEq (Ground i n c) := fun _ _ => Classical.propDecidable _

variable {i n : ℕ}

def parity (x : Axis i n → Bool) : Bool :=
  decide ((∑ j, if x j then (1 : F) else 0) = 0)

def flip (j : Axis i n) (x : Axis i n → Bool) : Axis i n → Bool :=
  fun l => if l = j then !(x l) else x l

theorem flip_flip (j : Axis i n) : Function.Involutive (flip j) := by
  intro x
  funext l
  by_cases h : l = j <;> simp [flip, h]

theorem parity_flip (j : Axis i n) (x : Axis i n → Bool) :
    parity (flip j x) = !(parity x) := by
  have rest : (∑ l ∈ univ.erase j, if flip j x l then (1 : F) else 0) =
      ∑ l ∈ univ.erase j, if x l then (1 : F) else 0 :=
    sum_congr rfl fun l hl => by simp [flip, (mem_erase.mp hl).1]
  have two : (1 : F) + 1 = 0 := by decide
  unfold parity
  rw [← add_sum_erase univ (fun l => if flip j x l then (1 : F) else 0) (mem_univ j),
    ← add_sum_erase univ (fun l => if x l then (1 : F) else 0) (mem_univ j), rest]
  rcases bit (∑ l ∈ univ.erase j, if x l then (1 : F) else 0) with h | h <;>
    rw [h] <;> cases hx : x j <;> simp [flip, hx, two]

/-- The first label is shared on every axis. The second label is shared
on the first i axes only. -/
def pick (s : Bool) (x : Axis i n → Bool) (j : Axis i n) : Option Bool :=
  if x j then some (Sum.elim (fun _ => false) (fun _ => if s then !(parity x) else parity x) j)
  else none

def block (c : ℕ) (s : Bool) (x : Axis i n → Bool) : Ground i n c → Bool
  | .inl (j, a) => decide (pick s x j = a)
  | .inr _ => true

theorem recover {c : ℕ} {s t : Bool} {x y : Axis i n → Bool}
    (eq : block c s x = block c t y) : x = y := by
  funext j
  have test := congrFun eq (.inl (j, none))
  cases hx : x j <;> cases hy : y j <;> simp [block, pick, hx, hy] at test ⊢

theorem block_size (c : ℕ) (s : Bool) (x : Axis i n → Bool) :
    (labels (block c s x)).card = i + n + c := by
  let embed : Axis i n ⊕ Fin c → Ground i n c :=
    Sum.elim (fun j => .inl (j, pick s x j)) Sum.inr
  have inj : Function.Injective embed := by
    let proj : Ground i n c → Axis i n ⊕ Fin c := Sum.elim (fun z => .inl z.1) Sum.inr
    have left : Function.LeftInverse proj embed := by rintro (j|b) <;> rfl
    exact left.injective
  have image : labels (block c s x) = univ.image embed := by
    ext u
    rw [labels, mem_filter]
    rcases u with ⟨j, a⟩ | b
    · simp [block, mem_image, embed, Sum.exists]
    · exact iff_of_true (by simp [block])
        (mem_image.mpr ⟨.inr b, mem_univ _, rfl⟩)
  rw [image, card_image_of_injective _ inj, card_univ]
  simp [Axis, Fintype.card_sum]

def shared (n : ℕ) (v : Fin i → Bool) : Axis i n → Bool := Sum.elim v (fun _ => false)

def common (i n : ℕ) := univ.image (shared (i := i) n)

def active (i n : ℕ) := univ \ common i n

theorem common_size (i n : ℕ) : (common i n).card = 2^i := by
  have inj : Function.Injective (shared (i := i) n) :=
    fun _ _ e => funext fun j => congrFun e (.inl j)
  rw [common, card_image_of_injective _ inj, card_univ, Fintype.card_fun]
  simp

theorem common_eq (c : ℕ) {x : Axis i n → Bool} (hx : x ∈ common i n) :
    block c false x = block c true x := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hx
  funext u
  rcases u with ⟨j|j, a⟩ | b <;> simp [block, pick, shared]

theorem active_ne (c : ℕ) {x : Axis i n → Bool} (hx : x ∈ active i n) :
    block c false x ≠ block c true x := by
  intro eq
  apply (mem_sdiff.mp hx).2
  refine mem_image.mpr ⟨fun j => x (.inl j), mem_univ _, ?_⟩
  funext j
  rcases j with j | j
  · rfl
  · have test := congrFun eq (.inl (.inr j, some (parity x)))
    cases he : x (.inr j)
    · rfl
    · cases hp : parity x <;> simp [block, pick, he, hp] at test

variable {c : ℕ}

/-- Each surviving block occurs exactly once. -/
def side (i n c : ℕ) (s : Bool) (z : Ground i n c → Bool) : ℕ :=
  if z ∈ (active i n).image (block c s) then 1 else 0

theorem side_volume (i n c : ℕ) (s : Bool) :
    (∑ z, side i n c s z) + 2^i = 2^(i+n) := by
  let D := (active i n).image (block c s)
  have count : (∑ z, side i n c s z) = D.card := by
    change (∑ z, if z ∈ D then (1 : ℕ) else 0) = D.card
    rw [← sum_filter, show (univ.filter fun z => z ∈ D) = D by ext; simp]
    simp
  have inj : Function.Injective (block (i := i) (n := n) c s) := fun _ _ => recover
  rw [count, show D.card = (active i n).card from card_image_of_injective _ inj,
    ← common_size i n, active, card_sdiff_add_card_eq_card (subset_univ _), card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem disjoint_sides (i n c : ℕ) (z : Ground i n c → Bool) :
    side i n c false z = 0 ∨ side i n c true z = 0 := by
  by_cases h : z ∈ (active i n).image (block c false)
  · right
    apply ite_eq_right
    intro e
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨y, _, hy⟩ := mem_image.mp e
    have : y = x := recover hy
    subst y
    exact active_ne c hx hy.symm
  · exact Or.inl (ite_eq_right h)

theorem fixed_sides (i n c : ℕ) (s : Bool) : FixedBlocks (side i n c s) (i+n+c) := by
  intro z hz
  have m : z ∈ (active i n).image (block c s) := by
    by_contra h
    exact hz (ite_eq_right h)
  obtain ⟨x, _, rfl⟩ := mem_image.mp m
  exact block_size c s x

theorem side_count (s : Bool) (E : Finset (Ground i n c)) :
    containsCount (side i n c s) E =
      ∑ x ∈ active i n, if E ⊆ labels (block c s x) then 1 else 0 := by
  have inj : Function.Injective (block (i := i) (n := n) c s) := fun _ _ => recover
  unfold containsCount
  rw [sum_filter]
  let D := (active i n).image (block c s)
  let g := fun z => if E ⊆ labels z then side i n c s z else 0
  have off : ∀ z ∈ (univ : Finset (Ground i n c → Bool)), z ∉ D → g z = 0 := by
    intro z _ h
    have zero : side i n c s z = 0 := ite_eq_right h
    simp [g, zero]
  change ∑ z, g z = _
  rw [← sum_subset (subset_univ D) off]
  unfold D
  rw [sum_image inj.injOn]
  unfold g
  exact sum_congr rfl fun x hx => by
    have mem := mem_image_of_mem (block c s) hx
    simp only [side, ite_eq_left mem]

/-- A test on fewer labels than axes misses an axis. Flipping it exchanges
the two parities without changing the answers to any of those labels. -/
theorem side_agree (hn : 0 < n) (E : Finset (Ground i n c)) (small : E.card < i+n) :
    containsCount (side i n c false) E = containsCount (side i n c true) E := by
  let proj : Ground i n c → Axis i n := Sum.elim Prod.fst (fun _ => .inr ⟨0, hn⟩)
  have lt : (E.image proj).card < (univ : Finset (Axis i n)).card := by
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact card_image_le.trans_lt small
  obtain ⟨j, _, missing⟩ := exists_mem_notMem_of_card_lt_card lt
  have fixed (x : Axis i n → Bool) (l : Ground i n c) (hl : l ∈ E) :
      block c false x l = block c true (flip j x) l := by
    have diff : proj l ≠ j := fun e => missing (mem_image.mpr ⟨l, hl, e⟩)
    rcases l with ⟨m, a⟩ | b
    · change m ≠ j at diff
      have same : flip j x m = x m := ite_eq_right diff
      simp [block, pick, same, parity_flip]
    · rfl
  have test (x : Axis i n → Bool) :
      E ⊆ labels (block c false x) ↔ E ⊆ labels (block c true (flip j x)) := by
    simp only [subset_iff, labels, mem_filter, mem_univ, true_and]
    exact ⟨fun h l hl => (fixed x l hl).symm.trans (h hl),
      fun h l hl => (fixed x l hl).trans (h hl)⟩
  let count (s : Bool) (x : Axis i n → Bool) : ℕ :=
    if E ⊆ labels (block c s x) then 1 else 0
  have all : ∑ x, count false x = ∑ x, count true x := by
    let e : Equiv.Perm (Axis i n → Bool) :=
      ⟨flip j, flip j, flip_flip j, flip_flip j⟩
    apply Fintype.sum_equiv e
    intro x
    change count false x = count true (flip j x)
    simp only [count, test]
  have cancel : ∑ x ∈ common i n, count false x = ∑ x ∈ common i n, count true x :=
    sum_congr rfl fun x hx => by simp only [count, common_eq c hx]
  rw [side_count, side_count]
  change ∑ x ∈ active i n, count false x = ∑ x ∈ active i n, count true x
  have partition (s : Bool) :
      (∑ x ∈ active i n, count s x) + (∑ x ∈ common i n, count s x) = ∑ x, count s x :=
    sum_sdiff (subset_univ _)
  exact Nat.add_right_cancel ((partition false).trans
    (all.trans ((partition true).symm.trans (by rw [cancel]))))

end TradeConstruction

open TradeConstruction

/-- All candidate volumes are attained by fixed-size blocks on a sufficiently
large finite ground set. The construction uses only multiplicities zero and one. -/
theorem fixed_trade_exists (t i k : ℕ) (hi : i ≤ t) (hk : t < k) :
    ∃ (I : Type) (_ : Fintype I) (a b : (I → Bool) → ℕ),
      IsFixedTrade a b t k ∧ (∑ x, a x) + 2^i = 2^(t+1) := by
  let n := t+1-i
  let c := k-(t+1)
  have dim : i+n = t+1 := Nat.add_sub_of_le (by omega)
  have size : i+n+c = k := by unfold c; omega
  refine ⟨Ground i n c, inferInstance, side i n c false, side i n c true,
    ⟨hk.le, ?_, ?_, disjoint_sides i n c, ?_⟩, ?_⟩
  · exact size ▸ fixed_sides i n c false
  · exact size ▸ fixed_sides i n c true
  · intro E he
    exact side_agree (by omega) E (by omega)
  · exact (side_volume i n c false).trans (by rw [dim])

theorem trade_exists (t i : ℕ) (hi : i ≤ t) :
    ∃ (I : Type) (_ : Fintype I) (a b : (I → Bool) → ℕ),
      IsTrade a b t ∧ (∑ x, a x) + 2^i = 2^(t+1) := by
  obtain ⟨I, fin, a, b, fixed, vol⟩ := fixed_trade_exists t i (t+1) hi (Nat.lt_succ_self t)
  exact ⟨I, fin, a, b, fixed_to_trade a b t (t+1) fixed, vol⟩

end BinaryWalsh

#print axioms BinaryWalsh.TradeConstruction.Axis
#print axioms BinaryWalsh.TradeConstruction.Ground
#print axioms BinaryWalsh.TradeConstruction.parity
#print axioms BinaryWalsh.TradeConstruction.flip
#print axioms BinaryWalsh.TradeConstruction.flip_flip
#print axioms BinaryWalsh.TradeConstruction.parity_flip
#print axioms BinaryWalsh.TradeConstruction.pick
#print axioms BinaryWalsh.TradeConstruction.block
#print axioms BinaryWalsh.TradeConstruction.recover
#print axioms BinaryWalsh.TradeConstruction.block_size
#print axioms BinaryWalsh.TradeConstruction.shared
#print axioms BinaryWalsh.TradeConstruction.common
#print axioms BinaryWalsh.TradeConstruction.active
#print axioms BinaryWalsh.TradeConstruction.common_size
#print axioms BinaryWalsh.TradeConstruction.common_eq
#print axioms BinaryWalsh.TradeConstruction.active_ne
#print axioms BinaryWalsh.TradeConstruction.side
#print axioms BinaryWalsh.TradeConstruction.side_volume
#print axioms BinaryWalsh.TradeConstruction.disjoint_sides
#print axioms BinaryWalsh.TradeConstruction.fixed_sides
#print axioms BinaryWalsh.TradeConstruction.side_count
#print axioms BinaryWalsh.TradeConstruction.side_agree
#print axioms BinaryWalsh.fixed_trade_exists
#print axioms BinaryWalsh.trade_exists
