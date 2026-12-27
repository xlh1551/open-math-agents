import UrospermumPoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k n o p q r s u v w x y : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

abbrev UroCode := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def uroCodes (R b : ℕ) :=
  range (2^(b+1)) ×ˢ (range (2*R+1) ×ˢ (range 2 ×ˢ (range 2 ×ˢ (range 2 ×ˢ
    ((mhnPrior_quillAll R).filter (fun w => Odd (w+1)))))))

def uroC (i v : ℕ) := if i=0 then 1 else 2^v

def uroL (i v d : ℕ) := if i=0 then 2^v*d^2+1 else d^2+2^v

def uroX (i s r v d : ℕ) :=
  if s=0 then d*2^(r/2+(v+3)/2)+uroL i v d else uroL i v d

def uroY (i s r v d : ℕ) := d*uroRight s r v (uroC i v)

def uroSwap (o x y : ℕ) := if o=0 then x else y

noncomputable def uroResult (R K r o d X Y : ℕ) :=
  (lmnFiber R R (K+3) (uroSwap o X Y) d (uroSwap o Y X)).image (fun t => t*r%2^R)

noncomputable def uroRow (R K : ℕ) (x : UroCode) :=
  let r := x.1
  let v := x.2.1
  let i := x.2.2.1
  let s := x.2.2.2.1
  let o := x.2.2.2.2.1
  let d := x.2.2.2.2.2+1
  uroResult R K r o d (uroX i s r v d) (uroY i s r v d)

noncomputable def uroLayer (R B b : ℕ) := (uroCodes R b).biUnion (uroRow R (B-b))

noncomputable def uroAll (R B : ℕ) := (range (B+1)).biUnion (uroLayer R B)

theorem uro_row_card {x : UroCode} (room : K+3≤R) (hx : x∈uroCodes R b) :
    (uroRow R K x).card≤2^(K+2) := by
  obtain ⟨_,hw⟩ := mem_filter.mp (mem_product.mp (mem_product.mp (mem_product.mp
    (mem_product.mp (mem_product.mp hx).2).2).2).2).2
  apply card_image_le.trans
  rw [show K+2=R-R+(K+3)-1 by omega]
  exact lmn_fiber_card room le_rfl hw _ _

theorem uro_subset (R B : ℕ) : uroAll R B ⊆ range (2^R) := by
  intro x hx
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨code,_,hit⟩ := mem_biUnion.mp h
  obtain ⟨t,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

#print axioms uro_row_card
#print axioms uro_subset

end FiveSeedForest
