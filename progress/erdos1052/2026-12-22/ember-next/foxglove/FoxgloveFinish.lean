import FoxgloveTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem fox_table (pos : 0<t) (top : t≤9) (large : 180 < |R|) (sm : |R|≤511) :
    elderCheck t R=true := by
  let i : Fin 331 := ⟨R.natAbs-181,by rw [←Int.natCast_natAbs] at sm large;omega⟩
  have row : elderCheck t ((i.val:ℤ)+181)=true ∧ elderCheck t (-((i.val:ℤ)+181))=true := by
    interval_cases t
    · exact fox_row1 i
    · exact fox_row2 i
    · exact fox_row3 i
    · exact fox_row4 i
    · exact fox_row5 i
    · exact fox_row6 i
    · exact fox_row7 i
    · exact fox_row8 i
    · exact fox_row9 i
  have val : (i.val:ℤ)+181=|R| := by
    rw [←Int.natCast_natAbs] at large ⊢
    unfold i
    dsimp
    omega
  rw [val] at row
  rcases le_total 0 R with plus|minus
  · rw [abs_of_nonneg plus] at row;exact row.1
  rw [abs_of_nonpos minus,neg_neg] at row
  exact row.2

theorem fox_finite (H : EustData e d f x j h u t m q)
    (eq : (q:ℤ)=2^u+(1-2^t*R)^2) (room : 224≤j)
    (cap : u≤17) (large : 180 < |R|) (sm : |R|≤511) : False := by
  have ht := H.time
  have check := fox_table (by omega : 0<t) (by omega) large sm
  have cast : 2^u+((1-(2:ℤ)^t*R)^2).toNat=q := by
    have := sq_nonneg (1-(2:ℤ)^t*R)
    have : ((2:ℕ)^u:ℤ)+((1-(2:ℤ)^t*R)^2).toNat=q := by
      rw [Int.toNat_of_nonneg this];push_cast;exact eq.symm
    exact_mod_cast this
  simp only [elderCheck,show 2*t-1=u by omega,cast,Bool.or_eq_true,beq_iff_eq] at check
  obtain ⟨T,sq,adj⟩ := eust_square eq
  have rp := Nat.le_mul_of_pos_left R.natAbs (show 0<2^t by positivity)
  rw [←Int.natCast_natAbs] at large
  have ts := Nat.pow_le_pow_left (by omega : 2≤T) 2
  have off : q≠1+2^u := by linarith only [ts,sq]
  have main : 1*d^2+2^u ≡ d*q [MOD 2^j] := by rw [one_mul,H.hu];exact H.high.main
  have pow : 1*2^(4*56)∣2^j := by rw [one_mul];exact pow_dvd_pow _ room
  exact dill_tail main (check.resolve_left off) pow H.legal (by have := H.high.big;omega)

theorem fox_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) : 511 < |R| := by
  by_contra! sm
  have cap := (fox_small bad upper res sm).2.2.1
  obtain ⟨_,A⟩ := elder_data bad upper
  obtain ⟨f,x,m,q,H,_⟩ := eust_data bad upper res
  obtain ⟨oe,small,eight,md⟩ := eust_residue bad upper H res
  have ep : 0<e := by omega
  have stop := fox_window H.time ep (k:=0) A.below (R:=R) (by norm_num;omega)
  have eq := (fox_offset H oe small eight md).resolve_right stop.not_gt
  exact fox_finite H eq (by have := A.room;omega) cap (elder_upper bad upper res).1 sm

open FiveNoFive FiveSuccessorCatalog

theorem fox_height_all {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ R [ZMOD padicValNat 2 n])
    (sm : |R|≤511) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact sm.not_gt (fox_upper ⟨n,S,D,free,rfl,fail⟩ upper res)

#print axioms fox_table
#print axioms fox_finite
#print axioms fox_upper
#print axioms fox_height_all

end FiveSeedForest
