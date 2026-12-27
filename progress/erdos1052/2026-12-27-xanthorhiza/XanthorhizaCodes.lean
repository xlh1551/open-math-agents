import WahlenbergiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

def xrhH (i v : ℕ) := if i=0 then 1 else 2^v
def xrhV (i v : ℕ) := if i=0 then 2^v else 1

def xrhX (i s t v d : ℕ) :=
  let P := xrhH i v*d^2+2^t*xrhV i v
  if s=0 then d*2^((v+3)/2)+P else P

def xrhY (i s t v d : ℕ) :=
  let A := xrhH i v+2^t*xrhV i v+xrhV i v
  d*(if s=0 then A else A+2^((v+3)/2))

noncomputable def xrhIRow (R K : ℕ) (y : ℕ × UroCode) :=
  let x := y.2
  let t := x.1
  let v := x.2.1
  let i := x.2.2.1
  let s := x.2.2.2.1
  let o := x.2.2.2.2.1
  let d := x.2.2.2.2.2+1
  vlsResult R K y.1 t o d (xrhX i s t v d) (xrhY i s t v d)

noncomputable def xrhILayer (R B b : ℕ) :=
  (range (2^(b+1)) ×ˢ uroCodes R b).biUnion (xrhIRow R (B-(2*b+1)))

noncomputable def xrhIAll (R B : ℕ) :=
  ((range (B+1)).filter (fun b => 2*b+1≤B)).biUnion (xrhILayer R B)

theorem xrh_irow_card {y : ℕ × UroCode} (room : K+3≤R)
    (hy : y∈range (2^(b+1)) ×ˢ uroCodes R b) : (xrhIRow R K y).card≤2^(K+2) := by
  have hx := (mem_product.mp hy).2
  obtain ⟨_,hw⟩ := mem_filter.mp (mem_product.mp (mem_product.mp (mem_product.mp
    (mem_product.mp (mem_product.mp hx).2).2).2).2).2
  apply card_image_le.trans
  rw [show K+2=R-R+(K+3)-1 by omega]
  exact lmn_fiber_card room le_rfl hw _ _

theorem xrh_isubset (R B : ℕ) : xrhIAll R B ⊆ range (2^R) := by
  intro x hx
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨code,_,hit⟩ := mem_biUnion.mp h
  obtain ⟨z,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

noncomputable def xrhFRow (R K : ℕ) (y : ℕ × ℕ × UroCode) :=
  let x := y.2.2
  let D := 2*y.2.1+1
  let t := 2*x.1+1
  let v := x.2.1
  let i := x.2.2.1
  let s := x.2.2.2.1
  let o := x.2.2.2.2.1
  let d := x.2.2.2.2.2+1
  whgResult true R K D y.1 t o d (xrhX i s t v d) (xrhY i s t v d)

noncomputable def xrhFLayer (R B b : ℕ) :=
  (range (2^(b+2)) ×ˢ (range (2^(b+1)) ×ˢ uroCodes R b)).biUnion (xrhFRow R (B-(3*b+4)))

noncomputable def xrhFAll (R B : ℕ) :=
  ((range (B+1)).filter (fun b => 3*b+4≤B)).biUnion (xrhFLayer R B)

theorem xrh_frow_card {y : ℕ × ℕ × UroCode} (room : K+3≤R)
    (hy : y∈range (2^(b+2)) ×ˢ (range (2^(b+1)) ×ˢ uroCodes R b)) :
    (xrhFRow R K y).card≤2^(K+2)*2 := by
  have hx := (mem_product.mp (mem_product.mp hy).2).2
  obtain ⟨_,hw⟩ := mem_filter.mp (mem_product.mp (mem_product.mp (mem_product.mp
    (mem_product.mp (mem_product.mp hx).2).2).2).2).2
  exact whg_result_card true room ⟨y.2.1,rfl⟩ hw _ _ _ _ _

theorem xrh_fsubset (R B : ℕ) : xrhFAll R B ⊆ range (2^R) := by
  intro x hx
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨code,_,hit⟩ := mem_biUnion.mp h
  obtain ⟨z,_,seen⟩ := mem_biUnion.mp hit
  exact (mem_filter.mp seen).1

#print axioms xrh_irow_card
#print axioms xrh_isubset
#print axioms xrh_frow_card
#print axioms xrh_fsubset

end FiveSeedForest
