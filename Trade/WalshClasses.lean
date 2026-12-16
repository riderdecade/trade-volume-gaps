import Trade.WalshSlice
import Trade.WalshMajority
import Trade.WalshTriangles
import Trade.EqualSlices

/-! The original partition and the partition after a three-quarter cut. -/
noncomputable section
open scoped Classical
open Finset
namespace BinaryWalsh.Slice
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]
    {f : V → ℚ} {p q r s : Module.Dual F V}

def block (f : V → ℚ) (p : Module.Dual F V) :=
  (S f).filter (fun s => p = s ∨ dist f p s = 1/2)

def blocks (f : V → ℚ) := (S f).image (block f)

theorem mem_block : s ∈ block f p ↔ s ∈ S f ∧ (p = s ∨ dist f p s = 1/2) := mem_filter

theorem block_self (hp : p ∈ S f) : p ∈ block f p := mem_block.mpr ⟨hp,.inl rfl⟩

theorem block_in (hp : p ∈ S f) : block f p ∈ blocks f := mem_image_of_mem _ hp

theorem sub (p : Module.Dual F V) : block f p ⊆ S f := filter_subset _ _

variable (h : Obstruction f)
include h

theorem block_eq (hp : p ∈ S f) (hq : q ∈ block f p) : block f p = block f q := by
  obtain ⟨qS,pq⟩ := mem_block.mp hq
  let P : {u // W f u ≠ 0} := ⟨p,mem_S.mp hp⟩
  let Q : {u // W f u ≠ 0} := ⟨q,mem_S.mp qS⟩
  have equiv := half_equivalence f h.grid (unit_spectrum h.grid h.lt) h.bounds
  have a : P = Q ∨ dist f P Q = 1/2 := pq.imp_left Subtype.ext
  ext x
  rw [mem_block,mem_block]
  apply and_congr_right
  intro hx
  let X : {u // W f u ≠ 0} := ⟨x,mem_S.mp hx⟩
  have e (u : {u // W f u ≠ 0}) : (u.val = x ∨ dist f u x = 1/2) ↔
      u = X ∨ dist f u X = 1/2 := by simp [X,Subtype.ext_iff]
  exact (e P).trans (Iff.trans ⟨equiv.trans (equiv.symm a),equiv.trans a⟩ (e Q).symm)

theorem far (hp : p ∈ S f) (hq : q ∈ S f) (ne : block f p ≠ block f q) :
    3/4 ≤ dist f p q :=
  h.cross_lower (mem_S.mp hp) (mem_S.mp hq) (fun e => ne (congrArg _ e))
    (fun e => ne (block_eq h hp (mem_block.mpr ⟨hq,.inr e⟩)))

theorem disjoint_blocks (hp : p ∈ S f) (hq : q ∈ S f) (ne : block f p ≠ block f q) :
    Disjoint (block f p) (block f q) :=
  Finset.disjoint_left.mpr fun _ a b => ne ((block_eq h hp a).trans (block_eq h hq b).symm)

/-- A defect outside a block forces all its corrected signs to coincide. -/
theorem equal_on_bad (hp : p ∈ S f) (hq : q ∈ S f) (ne : block f p ≠ block f q)
    (hr : r ∈ block f p) {x : V} (bx : bad f q x) :
    W f p * chi p x = W f r * chi r x := by
  obtain ⟨sr,e|d⟩ := mem_block.mp hr
  · rw [e]
  have u := unit_spectrum h.grid h.lt
  have rp : r ≠ p := by
    rintro rfl
    rw [dist_self _ _ (u _ (mem_S.mp sr))] at d
    norm_num at d
  have rq : r ≠ q := fun e => ne ((block_eq h hp hr).trans (congrArg _ e))
  have z := h.unique_cross_pair (mem_S.mp hp) (mem_S.mp hq) (mem_S.mp sr)
    (far h hp hq ne) rp rq
  rw [add_right_comm] at z
  by_contra diff
  exact h.half_match (mem_S.mp hp) (mem_S.mp sr) (mem_S.mp hq) d z diff bx

theorem pair_size (hp : p ∈ S f) (hq : q ∈ S f) (ne : block f p ≠ block f q) :
    2 * ((block f p).card + (block f q).card) < (S f).card := by
  obtain ⟨x,a,b⟩ := h.overlap p q (mem_S.mp hp) (mem_S.mp hq)
    (fun e => ne (congrArg _ e))
  rw [← card_union_of_disjoint (disjoint_blocks h hp hq ne)]
  apply bad_subset_lt f _ rfl (fun _ hs => unit_spectrum h.grid h.lt _ (mem_S.mp hs))
    x (bad_ne_zero a) _ (union_subset (sub _) (sub _))
  intro z hz
  unfold bad at a b ⊢
  rcases mem_union.mp hz with m|m
  · rw [mul_assoc, ← equal_on_bad h hp hq ne m b, ← mul_assoc]
    exact a
  · rw [mul_assoc, ← equal_on_bad h hq hp ne.symm m a, ← mul_assoc]
    exact b

theorem five (hp : p ∈ S f) (hq : q ∈ S f) (ne : block f p ≠ block f q) :
    5 ≤ (blocks f).card := by
  refine five_classes (S f) _ ?_ ?_ ?_
  · intro x hx
    exact mem_biUnion.mpr ⟨_,block_in hx,block_self hx⟩
  · exact Finset.one_lt_card.mpr ⟨_,block_in hp,_,block_in hq,ne⟩
  · intro A hA B hB n
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
    exact pair_size h hu hv n

def rep (A : ↥(blocks f)) : Module.Dual F V := Classical.choose (mem_image.mp A.property)

omit h in
theorem rep_spec (A : ↥(blocks f)) : rep A ∈ S f ∧ block f (rep A) = A.val :=
  Classical.choose_spec (mem_image.mp A.property)

theorem cut_outside (many : 5 ≤ (blocks f).card) (r s : Module.Dual F V)
    (hr : r ∈ S f) (hs : s ∈ S f) :
    ∃ p q, Data f p q ∧ block f r ≠ block f p ∧ block f r ≠ block f q ∧
      block f s ≠ block f p ∧ block f s ≠ block f q := by
  let E := fun A B : ↥(blocks f) => dist f (rep A) (rep B) = 3/4
  have bound (A B : ↥(blocks f)) (n : A ≠ B) : 3/4 ≤ dist f (rep A) (rep B) := by
    apply far h (rep_spec A).1 (rep_spec B).1
    rw [(rep_spec A).2,(rep_spec B).2]
    exact fun e => n (Subtype.ext e)
  have dense : Collision.AvoidsTwo E := by
    apply Collision.avoidsTwo_of_matching E (by simpa using many)
    intro A B C ab ac bc
    exact h.matching (mem_S.mp (rep_spec A).1) (mem_S.mp (rep_spec B).1)
      (mem_S.mp (rep_spec C).1) (bound A B ab) (bound A C ac) (bound B C bc)
  obtain ⟨A,B,e,ra,rb,sa,sb⟩ := dense ⟨_,block_in hr⟩ ⟨_,block_in hs⟩
  have pa := (rep_spec A).1
  have pb := (rep_spec B).1
  have cut : Data f (rep A) (rep B) := ⟨h,pa,pb,e,fun _ hz =>
    h.unique_cross_pair (mem_S.mp pa) (mem_S.mp pb) (mem_S.mp hz)
      (le_of_eq (Eq.symm (show dist f (rep A) (rep B) = 3/4 from e)))⟩
  refine ⟨_,_,cut,?_⟩
  rw [(rep_spec A).2,(rep_spec B).2]
  exact ⟨fun e => ra (Subtype.ext e), fun e => rb (Subtype.ext e),
    fun e => sa (Subtype.ext e), fun e => sb (Subtype.ext e)⟩

end BinaryWalsh.Slice
#print axioms BinaryWalsh.Slice.block_eq
#print axioms BinaryWalsh.Slice.far
#print axioms BinaryWalsh.Slice.disjoint_blocks
#print axioms BinaryWalsh.Slice.equal_on_bad
#print axioms BinaryWalsh.Slice.pair_size
#print axioms BinaryWalsh.Slice.five
#print axioms BinaryWalsh.Slice.rep_spec
#print axioms BinaryWalsh.Slice.cut_outside
