import Trade.WalshClasses
import Trade.WalshSigns

/-! Compare the two partitions. A block outside the cut fills one whole group.
An endpoint block would have to contain a group strictly smaller than that. -/
noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh.Slice
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]
    {f : V → ℚ} {p q r s : Module.Dual F V}

theorem in_remainder (hr : r ∈ S f) (a : block f r ≠ block f p)
    (b : block f r ≠ block f q) : r ∈ R f p q :=
  mem_R.mpr ⟨fun e => b (congrArg _ e),fun e => a (congrArg _ e),hr⟩

variable (u : Data f p q)
include u

theorem endpoint_bad {x : V} (hx : H f p q x ≠ 0) : bad f p x ∨ bad f q x := by
  have hp := unit_spectrum u.obs.grid u.obs.lt p (mem_S.mp u.hp)
  have hq := unit_spectrum u.obs.grid u.obs.lt q (mem_S.mp u.hq)
  have ha : |W f p * W f q| = 1 := by rw [abs_mul, hp,hq,mul_one]
  have c := mask_side (f := f) (p := p+q) ha x hx
  have ne : f x ≠ 0 := fun e => hx (by simp [H,mask,e])
  by_contra! no
  have a := defect_sign f p hp x
  have b := defect_sign f q hq x
  rw [ite_eq_right no.1] at a
  rw [ite_eq_right no.2] at b
  have e : W f p * chi p x = W f q * chi q x := mul_left_cancel₀ ne (a.trans b.symm)
  have a1 : (W f p * chi p x) * (W f q * chi q x) = 1 := by
    rw [← e, ← abs_mul_abs_self, corrected_abs _ _ hp, mul_one]
  rw [mul_mul_mul_comm, ← chi_add, c,mul_neg, ← abs_mul_abs_self,ha] at a1
  norm_num at a1

theorem group_inside (hr : r ∈ R f p q) : group f p q r ⊆ block f r := by
  intro s hs
  obtain ⟨hs,e⟩ := mem_group.mp hs
  exact mem_block.mpr ⟨(mem_R.mp hs).2.2, or_iff_not_imp_left.mpr (fun ne =>
    same_half u hr hs ne e)⟩

theorem outer_group (hr : r ∈ S f) (a : block f r ≠ block f p)
    (b : block f r ≠ block f q) : group f p q r = block f r := by
  have sr := in_remainder hr a b
  apply Finset.Subset.antisymm (group_inside u sr)
  intro s hs
  have be := block_eq u.obs hr hs
  have ss := in_remainder (sub r hs) (be ▸ a) (be ▸ b)
  refine mem_group.mpr ⟨ss, (same_iff u sr ss).mpr ?_⟩
  intro x hx
  rcases endpoint_bad u hx with e|e
  · exact equal_on_bad u.obs hr u.hp a hs e
  · exact equal_on_bad u.obs hr u.hq b hs e

theorem outer_count (hr : r ∈ S f) (a : block f r ≠ block f p)
    (b : block f r ≠ block f q) :
    2 * (block f r).card = (constantChars (H f p q)).card := by
  rw [← outer_group u hr a b]
  exact group_count u (in_remainder hr a b)

omit u
variable (h : Obstruction f) (many : 5 ≤ (blocks f).card)
include h many

theorem equal_sizes (hr : r ∈ S f) (hs : s ∈ S f) :
    (block f r).card = (block f s).card := by
  obtain ⟨p,q,cut,a,b,c,d⟩ := cut_outside h many r s hr hs
  have ca := outer_count cut hr a b
  have cb := outer_count cut hs c d
  omega

theorem singleton (hr : r ∈ S f) : (block f r).card = 1 := by
  obtain ⟨p,q,cut,a,b,_⟩ := cut_outside h many r r hr hr
  have hp := cut.hp
  have size := equal_sizes h many hr hp
  have self := block_self hp
  have low := Finset.card_pos.mpr (show (block f p).Nonempty from ⟨p,self⟩)
  by_contra hn
  have pos : 0 < ((block f p).erase p).card := by
    rw [card_erase_of_mem self]; omega
  obtain ⟨s,hs⟩ := card_pos.mp pos
  obtain ⟨ne,hs⟩ := mem_erase.mp hs
  have d := (mem_block.mp hs).2.resolve_left (Ne.symm ne)
  have nq : s ≠ q := by
    intro eq
    rw [eq,cut.distance] at d
    norm_num at d
  have sr : s ∈ R f p q := mem_R.mpr ⟨nq,ne,sub p hs⟩
  have group_sub : group f p q s ⊆ (block f p).erase p := by
    intro z hz
    refine mem_erase.mpr ⟨(mem_R.mp (mem_group.mp hz).1).2.1,?_⟩
    rw [block_eq h hp hs]
    exact group_inside cut sr hz
  have smaller := card_le_card group_sub
  rw [card_erase_of_mem self] at smaller
  have g := group_count cut sr
  have o := outer_count cut hr a b
  omega

theorem separated (hr : r ∈ S f) (hs : s ∈ S f) (ne : r ≠ s) :
    dist f r s ≠ 1/2 := by
  intro e
  have a : s ∈ block f r := mem_block.mpr ⟨hs,.inr e⟩
  have b := Finset.one_lt_card.mpr ⟨_,block_self hr,_,a,ne⟩
  rw [singleton h many hr] at b
  exact (lt_irrefl _ b)

theorem multiple_impossible : False := by
  obtain ⟨x,hx⟩ := spectrum_nonempty f ((mass_pos_iff f).mp h.pos)
  have xS : x ∈ S f := mem_S.mpr hx
  obtain ⟨p,q,cut,_⟩ := cut_outside h many x x xS xS
  have small := spectrum_bound cut fun _ hr _ hs =>
    separated h many (mem_R.mp hr).2.2 (mem_R.mp hs).2.2
  apply h.fail
  refine small_spectrum_gap f (S f) rfl (card_pos.mpr ⟨x,xS⟩) small
    (fun _ hz => unit_spectrum h.grid h.lt _ (mem_S.mp hz)) ?_ h.lt
  intro i hi j hj k hk ij ik jk hh
  have farij := h.cross_lower (mem_S.mp hi) (mem_S.mp hj) ij (separated h many hi hj ij)
  exact mem_S.mp hh (h.unique_cross_pair (mem_S.mp hi) (mem_S.mp hj) (mem_S.mp hk)
    farij ik.symm jk.symm)

end BinaryWalsh.Slice
#print axioms BinaryWalsh.Slice.in_remainder
#print axioms BinaryWalsh.Slice.endpoint_bad
#print axioms BinaryWalsh.Slice.group_inside
#print axioms BinaryWalsh.Slice.outer_group
#print axioms BinaryWalsh.Slice.outer_count
#print axioms BinaryWalsh.Slice.equal_sizes
#print axioms BinaryWalsh.Slice.singleton
#print axioms BinaryWalsh.Slice.separated
#print axioms BinaryWalsh.Slice.multiple_impossible
