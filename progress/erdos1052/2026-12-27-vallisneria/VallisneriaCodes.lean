import UrospermumComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

attribute [local irreducible] mhnPrior_quillAll

def vlsProduct (R m t z : ℕ) := z*(m*(z-1)+(2^R-t%2^R))

def vlsX (i s t v d : ℕ) :=
  if s=0 then 2^t*uroL i v d+d*2^(t/2+(v+3)/2) else 2^t*uroL i v d

def vlsY (i s t v d : ℕ) :=
  let A := 2^t*(1+2^v)+uroC i v
  d*(if s=0 then A else A+2^(t/2+(v+3)/2))

theorem vls_product_mod (base : 1≤R) (op : Odd p) (fac : e=p*r) (shift : r+t=m*(p-1)) :
    vlsProduct R m t (p%2^R)%2^R=e%2^R := by
  have rp := Nat.mod_modEq p (2^R)
  have nz : 0<p%2^R := by
    have md : (p%2^R)%2=1 := (show (p%2^R)%2=p%2 from rp.of_dvd (pow_dvd_pow 2 base)).trans
      (Nat.odd_iff.mp op)
    omega
  have pp := Nat.odd_iff.mp op
  have step : p%2^R-1 ≡ p-1 [MOD 2^R] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel nz,Nat.sub_add_cancel (by omega : 1≤p)]
    exact rp
  have inv : 2^R-t%2^R+t ≡ 0 [MOD 2^R] := by
    apply (((Nat.mod_modEq t (2^R)).symm).add_left (2^R-t%2^R)).trans
    rw [Nat.sub_add_cancel (Nat.mod_lt _ (by positivity : 0<(2:ℕ)^R)).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  rw [fac]
  apply rp.mul
  apply Nat.ModEq.add_right_cancel' t
  rw [shift,add_assoc]
  simpa only [add_zero] using (step.mul_left m).add inv

noncomputable def vlsResult (R K m t o d X Y : ℕ) :=
  (lmnFiber R R (K+3) (uroSwap o X Y) d (uroSwap o Y X)).image
    (fun z => vlsProduct R m t z%2^R)

noncomputable def vlsRow (R K : ℕ) (y : ℕ × UroCode) :=
  let x := y.2
  let t := x.1
  let v := x.2.1
  let i := x.2.2.1
  let s := x.2.2.2.1
  let o := x.2.2.2.2.1
  let d := x.2.2.2.2.2+1
  vlsResult R K y.1 t o d (vlsX i s t v d) (vlsY i s t v d)

noncomputable def vlsLayer (R B b : ℕ) :=
  (range (2^(b+1)) ×ˢ uroCodes R b).biUnion (vlsRow R (B-(2*b+1)))

noncomputable def vlsAll (R B : ℕ) :=
  ((range (B+1)).filter (fun b => 2*b+1≤B)).biUnion (vlsLayer R B)

theorem vls_row_card {y : ℕ × UroCode} (room : K+3≤R)
    (hy : y∈range (2^(b+1)) ×ˢ uroCodes R b) : (vlsRow R K y).card≤2^(K+2) := by
  have hx := (mem_product.mp hy).2
  obtain ⟨_,hw⟩ := mem_filter.mp (mem_product.mp (mem_product.mp (mem_product.mp
    (mem_product.mp (mem_product.mp hx).2).2).2).2).2
  apply card_image_le.trans
  rw [show K+2=R-R+(K+3)-1 by omega]
  exact lmn_fiber_card room le_rfl hw _ _

theorem vls_subset (R B : ℕ) : vlsAll R B ⊆ range (2^R) := by
  intro x hx
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨code,_,hit⟩ := mem_biUnion.mp h
  obtain ⟨z,_,rfl⟩ := mem_image.mp hit
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

#print axioms vls_product_mod
#print axioms vls_row_card
#print axioms vls_subset

end FiveSeedForest
