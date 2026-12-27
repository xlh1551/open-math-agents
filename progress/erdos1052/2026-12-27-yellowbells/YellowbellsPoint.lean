import YellowbellsQuotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def yblFloor (e j p t u : ℕ) : ℕ :=
  if e<2*j ∨ 3≤t then 8 else if 3≤u ∧ p%4=1 then 6 else 2

def yblAlignedFloor (e j t : ℕ) : ℕ :=
  if e<2*j ∨ 3≤t then 120 else 30

theorem ybl_point {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r=m*L+t) (cap : t≤35) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    (e<2*j ∨ u≤39) → 2^u*r≤4096*(yblFloor e j p t u)^2*p →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u width ratio
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,miss⟩
  obtain ⟨c,hc,lt,even,eight,six,_⟩ := ybl_quotient (u:=u) bad rfl pp fac per shift cap width
  have floor : yblFloor e j p t u≤c := by
    unfold yblFloor j
    split
    · have := eight (by assumption)
      omega
    split
    · have := six (by omega) (by omega)
      omega
    omega
  exact lt.not_ge (ratio.trans (Nat.mul_le_mul_right p
    (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left floor 2))))

theorem ybl_point_aligned {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (per : L=p-1 ∨ ∃ D, WhgPeriod p D L)
    (shift : r=m*L+t) (cap : t≤35) (align : YblAligned (padicValNat 2 n) p t) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := elmDistance e (2*j)
    (e<2*j ∨ u≤39) → 2^u*r≤4096*(yblAlignedFloor e j t)^2*p →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e j u width ratio
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,miss⟩
  obtain ⟨c,hc,lt,even,eight,_,extra⟩ := ybl_quotient (u:=u) bad rfl pp fac per shift cap width
  have div := extra align
  have floor : yblAlignedFloor e j t≤c := by
    unfold yblAlignedFloor j
    split
    · have := eight (by assumption)
      omega
    omega
  exact lt.not_ge (ratio.trans (Nat.mul_le_mul_right p
    (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left floor 2))))

theorem ybl_align (pp : p.Prime) (fac : e=p*r) (res : p%4=1)
    (shift : r=m*(p-1)+t) (om : m%2=1) (ot : t%2=1) : YblAligned e p t := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have even : 2∣m*(p-1) := dvd_mul_of_dvd_right (by omega) _
  have mr : 2∣r+m := by omega
  refine ⟨_,uro_shift_split op fac shift,mul_dvd_mul (show 2∣p/2 by omega) mr,?_⟩
  obtain ⟨v,ev⟩ := mr
  rw [ev,show p/2*(2*v)=p/2*v*2 by ring,pow_mul]
  rcases uro_shift_power pp op v with pos|neg
  · simpa only [one_pow] using pos.pow 2
  have sig := (ZMod.natCast_eq_natCast_iff _ _ _).mpr neg
  push_cast at sig
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [eq_neg_of_add_eq_zero_left sig,neg_sq,one_pow]

theorem ybl_ratio (width : u≤k) (bp : 0<b) (slope : b*r≤m*p)
    (factor : z≤c) (num : 2^k*m≤b*4096*z^2) : 2^u*r≤4096*c^2*p := by
  apply Nat.le_of_mul_le_mul_left _ bp
  calc
    b*(2^u*r) = 2^u*(b*r) := by ring
    _ ≤ 2^k*(m*p) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) width) slope
    _ = 2^k*m*p := by ring
    _ ≤ b*4096*z^2*p := Nat.mul_le_mul_right _ num
    _ ≤ b*4096*c^2*p := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor 2))
    _ = b*(4096*c^2*p) := by ring

theorem ybl_point_examples {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r)
    (shape : (p%4=1 ∧ r=5*(p-1)+3 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤23) ∨
      (p%4=1 ∧ r=9*(p-1)+5 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤21) ∨
      (p%8=1 ∧ r=7*(p/2)+1 ∧ elmDistance (padicValNat 2 n) (2*bayWidth d)≤15)) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  rcases shape with ⟨res,shift,width⟩|⟨res,shift,width⟩|⟨res,shift,width⟩
  · have aligned := ybl_align pp fac res shift (by decide) (by decide)
    refine ybl_point_aligned H free pp fac (Or.inl rfl) shift (by decide) aligned
      (Or.inr (by omega)) ?_
    exact ybl_ratio (b:=1) (m:=5) (z:=120) width (by decide) (by omega)
      (by unfold yblAlignedFloor;split <;> omega) (by decide)
  · have aligned := ybl_align pp fac res shift (by decide) (by decide)
    refine ybl_point_aligned H free pp fac (Or.inl rfl) shift (by decide) aligned
      (Or.inr (by omega)) ?_
    exact ybl_ratio (b:=1) (m:=9) (z:=120) width (by decide) (by omega)
      (by unfold yblAlignedFloor;split <;> omega) (by decide)
  refine ybl_point H free pp fac (Or.inr ⟨1,whg_half pp res⟩) shift (by decide)
    (Or.inr (by omega)) ?_
  by_cases du : 3≤elmDistance (padicValNat 2 n) (2*bayWidth d)
  · exact ybl_ratio (b:=2) (m:=7) (z:=6) width (by decide) (by omega)
      (by unfold yblFloor;split_ifs <;> omega) (by decide)
  have tiny : elmDistance (padicValNat 2 n) (2*bayWidth d)≤2 := by omega
  exact ybl_ratio (b:=2) (m:=7) (z:=2) tiny (by decide) (by omega)
    (by unfold yblFloor;split_ifs <;> omega) (by decide)

#print axioms ybl_point
#print axioms ybl_point_aligned
#print axioms ybl_align
#print axioms ybl_ratio
#print axioms ybl_point_examples

end FiveSeedForest
