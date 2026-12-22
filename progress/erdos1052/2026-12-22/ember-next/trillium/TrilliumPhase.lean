import StephanotisPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tri_eight (h1 : V/16=15) (h2 : U≤V) (h3 : V≤U+1)
    (high : endiveDigit ((127-U/2)%15)=true) (low : endiveDigit (V%15)=true)
    (prime : ¬11∣V/2+1) : V=255 := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at high low
  omega

theorem tri_thirteen (h1 : V/32=255) (h2 : U≤V) (h3 : V≤U+1)
    (high : endiveDigit ((4095-U/2)%15)=true) (low : endiveDigit (V%15)=true)
    (prime : ¬11∣V/2+1) : U/16=511 := by
  have split : V/15=544 ∨ V/15=545 ∨ V/15=546 := by omega
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at high low
  rcases split with e|e|e <;> omega

theorem tri_nine (H : RdoRun e d u g m t f x q a) : rdoU d a 9=511 := by
  have ap := H.ap
  obtain ⟨first,_,eleven⟩ := ste_one H
  have four : rdoV q m a 4=15 := by
    have lower := (ste_cut (by decide : 1≤4) (by omega) H).2
    have digit := (ste_digits H (by omega : 4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  have eight : rdoV q m a 8=255 := by
    obtain ⟨_,u8,v8⟩ := rdo_pair H (by omega : 8<a)
    have c := ste_cut (by decide : 7≤8) (by omega) H
    have high := (ste_digits H (by omega : 7<a)).1
    have prime := ste_avoid H (by omega : 7<a) (by decide) (by decide) (by decide) eleven
    rw [←c.1] at high
    rw [←c.2] at prime
    exact tri_eight (((ste_cut (by decide : 4≤8) (by omega) H).2).trans four)
      u8 v8 high (ste_digits H (by omega : 8<a)).2 prime
  obtain ⟨_,u13,v13⟩ := rdo_pair H (by omega : 13<a)
  have c := ste_cut (by decide : 12≤13) (by omega) H
  have high := (ste_digits H (by omega : 12<a)).1
  have prime := ste_avoid H (by omega : 12<a) (by decide) (by decide) (by decide) eleven
  rw [←c.1] at high
  rw [←c.2] at prime
  rw [←(ste_cut (by decide : 9≤13) (by omega) H).1]
  exact tri_thirteen (((ste_cut (by decide : 8≤13) (by omega) H).2).trans eight)
    u13 v13 high (ste_digits H (by omega : 13<a)).2 prime

theorem tri_ones (H : RdoRun e d u g m t f x q a) (deep : k<a) (hit : rdoU d a k=2^k-1) (le : i≤k) :
    rdoU d a i=2^i-1 := by
  rw [←(ste_cut le deep H).1,hit]
  have eq : 2^i*2^(k-i)=2^k := by rw [←pow_add,Nat.add_sub_of_le le]
  have pos : 0<2^(k-i) := by positivity
  have pp : 0<2^i := by positivity
  apply le_antisymm
  swap
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.sub_mul,one_mul,eq]
    omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pp,eq]
  have : 0<2^k := by positivity
  omega

def triGood (l b : ℕ) : Bool :=
  (List.range 9).all fun j => nymHigh l (b+(j+1)) (2^(b+(j+1))+(2^(j+1)-1))

theorem tri_table : ∀ x y : Fin 15, triGood (4*x.val+1) (4*y.val)=true →
    x.val=0 ∧ y.val=0 := by decide +kernel

theorem tri_test (H : RdoRun e d u g m t f x q a) (ip : i≤9) (hl : l=bayHeight d%60)
    (ba : b=a%60) : nymHigh l (b+i) (2^(b+i)+(2^i-1))=true := by
  have ap := H.ap
  have rm := H.room
  have high := nym_high H.bad H.main hl (by omega : a+i≤m)
  rw [(rdo_top H (by omega : i<a)).1,
    tri_ones H (by omega : 9<a) (tri_nine H) ip] at high
  rw [nymHigh,List.all_eq_true] at high ⊢
  intro r rr
  specialize high r rr
  have cycle : 2^60 ≡ 1 [MOD r] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rr
    rcases rr with rfl|rfl|rfl|rfl|rfl <;> decide
  have md := (nym_reduce cycle ba).mul_right (2^i)
  rw [←pow_add,←pow_add] at md
  have left := md.add_right (2^i-1)
  have right := md.mul_left (2^l)
  rw [←pow_add,←pow_add] at right
  unfold Nat.ModEq at left right
  rwa [left,right] at high

theorem tri_phase (H : RdoRun e d u g m t f x q a) :
    bayHeight d%60=1 ∧ 60∣a ∧ 134≤Nat.log 2 e := by
  have phase := (nym_data H.bad H.main).2.2
  have dv := H.dv
  have ap := H.ap
  have sz := H.size
  have rm := H.room
  let X : Fin 15 := ⟨bayHeight d%60/4,by omega⟩
  let Y : Fin 15 := ⟨a%60/4,by omega⟩
  have good : triGood (4*X.val+1) (4*Y.val)=true := by
    rw [triGood,List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    exact tri_test H (by omega : j+1≤9) (by unfold X;dsimp;omega) (by unfold Y;dsimp;omega)
  have out := tri_table X Y good
  dsimp only [X,Y] at out
  have lim := (qja_scale H.bad H.main H.small ap (by omega) H.before).2
  omega

#print axioms tri_eight
#print axioms tri_thirteen
#print axioms tri_nine
#print axioms tri_ones
#print axioms tri_table
#print axioms tri_test
#print axioms tri_phase

end FiveSeedForest
