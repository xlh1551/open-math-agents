import TithoniaIndex

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def tthWidth (m : ℕ) := if m%2=0 then 2 else 1

def tthDelta (m g C H T a b x y : ℕ) :=
  if m%2=0 then tgtDelta m g C H T a b x y else sldDelta m g C H T a b

def tthValue (m u v x y l : ℕ) :=
  let g := tthGap m u v
  tthDelta m g (tthSide u v) (2^((u+1)/2)) (2^((m+g-1)/2)) (tthPlus l) (tthMinus l) x y

abbrev TthCode := ℕ × ℕ × ℕ × ℕ

def tthCodes (m v : ℕ) :=
  range 128 ×ˢ (range (tthWidth m) ×ˢ (range (tthWidth m) ×ˢ range (tthLength v)))

noncomputable def tthRow (m v : ℕ) (z : TthCode) :=
  (sldFactors m 370 (tthValue m (2*z.1+1) v z.2.1 z.2.2.1 z.2.2.2)).image
    (fun r => ((r-tthGap m (2*z.1+1) v)/m)*r)

noncomputable def tthBand (m v : ℕ) := (tthCodes m v).biUnion (tthRow m v)
noncomputable def tthTail (m : ℕ) := (range 513).biUnion (tthBand m)
def tthQ : ℕ := 128*(2*513*2^128+2^141+513)

theorem tth_row_card (m v : ℕ) (z : TthCode) : (tthRow m v z).card≤5*m :=
  card_image_le.trans (sld_factors_card _ _ _)

theorem tth_band_card (m v : ℕ) :
    (tthBand m v).card≤5*m*tthWidth m*tthWidth m*128*tthLength v := by
  unfold tthBand
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=tthCodes m v) (fun z _ => tth_row_card m v z)).trans
  rw [sum_const,smul_eq_mul]
  unfold tthCodes
  simp only [card_product,card_range]
  exact le_of_eq (by ring)

theorem tth_geo (N k : ℕ) : ∑ v ∈ range N, (2:ℕ)^(k-v) ≤ 2^(k+1)+N := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      have := ih k
      rw [pow_succ 2 (k+1)]
      omega

theorem tth_tail_card (m : ℕ) :
    (tthTail m).card≤5*m*tthWidth m*tthWidth m*tthQ := by
  unfold tthTail
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range 513) (fun v _ => tth_band_card m v)).trans
  rw [←mul_sum,tthQ,←mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [tthLength,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have := tth_geo 513 140
  omega

#print axioms tth_row_card
#print axioms tth_band_card
#print axioms tth_geo
#print axioms tth_tail_card

end FiveSeedForest
