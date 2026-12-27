import AlnusConic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M δ p i j : ℕ}

def alnBox (p : ℕ) : Finset (ℕ×ℕ) := (range p) ×ˢ (range p)

structure AlnHits (M δ p : ℕ) (S : Finset (ℕ×ℕ)) : Prop where
  sub : S⊆alnBox p
  card : S.card=p-3
  hit : ∀ z∈S, allmNorm (M*z.1,M*z.2+1) ≡ δ [MOD p]

noncomputable def alnPull [Fact p.Prime] (M : ℕ) (z : ZMod p×ZMod p) : ℕ×ℕ :=
  ((z.1/M).val,((z.2-1)/M).val)

theorem aln_pull [Fact p.Prime] (md : ¬p∣M) (z : ZMod p×ZMod p) :
    (M:ZMod p)*(alnPull M z).1=z.1 ∧ (M:ZMod p)*(alnPull M z).2+1=z.2 := by
  have nz : (M:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp md
  simp only [alnPull,ZMod.natCast_zmod_val]
  constructor
  · field_simp
  · rw [show (M:ZMod p)*((z.2-1)/M)=z.2-1 by field_simp,sub_add_cancel]

theorem aln_pull_injective [Fact p.Prime] (md : ¬p∣M) :
    Function.Injective (alnPull (p:=p) M) := by
  intro z w eq
  obtain ⟨x,y⟩ := aln_pull md z
  rw [eq] at x y
  exact Prod.ext (x.symm.trans (aln_pull md w).1) (y.symm.trans (aln_pull md w).2)

theorem aln_hits (pp : p.Prime) (large : 3<p) (md : ¬p∣M) (nz : ¬p∣δ) :
    ∃ S, AlnHits M δ p S := by
  let : Fact p.Prime := ⟨pp⟩
  have nonzero : (δ:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp nz
  obtain ⟨A,card,point⟩ := aln_conic pp large δ nonzero
  refine ⟨A.image (alnPull M),?_,?_,?_⟩
  · intro w hw
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _),mem_range.mpr (ZMod.val_lt _)⟩
  · rw [card_image_of_injective _ (aln_pull_injective md),card]
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨x,y⟩ := aln_pull md z
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [allmNorm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,x,y]
  exact point z hz

theorem aln_reduce {S : Finset (ℕ×ℕ)} (hs : AlnHits M δ p S) (hit : (i%p,j%p)∈S) :
    allmNorm (M*i,M*j+1) ≡ δ [MOD p] := by
  have x := (Nat.mod_modEq i p).mul_left M
  have y := ((Nat.mod_modEq j p).mul_left M).add_right 1
  exact (((x.pow 2).add (x.mul y)).add (y.pow 2)).symm.trans (hs.hit _ hit)

#print axioms aln_pull
#print axioms aln_pull_injective
#print axioms aln_hits
#print axioms aln_reduce

end FiveSeedForest
