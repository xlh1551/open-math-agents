import ZabeliaCenter

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option synthInstance.maxSize 4096

local instance (s X Y : ℕ) : Decidable (zabPair s X Y) := by
  unfold zabPair
  infer_instance

theorem allm_table : ∀ s : Fin 4, ∀ x : Fin 9, ∀ y : Fin 8, zabPair s.val x.val y.val →
    ∀ i j : Fin 2,
      let X := 2*x.val+i.val
      let Y := 2*y.val+j.val
      7*X<8*(Y+1) → 8*Y≤7*(X+1) →
      endiveDigit (endiveDiff (2^((s.val+3)%4)) (X+1))=true →
      endiveDigit (Y%15)=true → zabPair ((s.val+1)%4) X Y := by
  dsimp only
  decide +kernel

theorem allm_square (large : 512≤T) (xp : X≤17)
    (lo : (112*T+X)^2<256*T*(49*T+Y+1))
    (hi : 256*T*(49*T+Y)<(112*T+X+1)^2) : 7*X<8*(Y+1) ∧ 8*Y≤7*(X+1) := by
  constructor
  · by_contra! no
    nlinarith only [lo,Nat.mul_le_mul_left (32*T) no,Nat.zero_le (X^2)]
  by_contra! no
  have h := Nat.mul_le_mul_left (32*T) (show 7*(X+1)+1≤8*Y by omega)
  nlinarith only [hi,h,Nat.pow_le_pow_left (show X+1≤18 by omega) 2,large]

theorem allm_high (large : 18≤k)
    (ok : endiveDigit (endiveDiff (2^(k+1)) (7*2^(k-2)+X+1))=true) :
    endiveDigit (endiveDiff (2^(((k-1)%4+3)%4)) (X+1))=true := by
  have phase := nerine_cycle (k-2)
  rw [show (k-2)%4=((k-1)%4+3)%4 by omega] at phase
  rw [show 2^(k+1)=8*2^(k-2) by
    rw [show 8=(2:ℕ)^3 by decide,←pow_add,show 3+(k-2)=k+1 by omega]] at ok
  have eq : endiveDiff (8*2^(k-2)) (7*2^(k-2)+X+1)=
      endiveDiff (2^(((k-1)%4+3)%4)) (X+1) := by
    unfold endiveDiff
    omega
  rwa [eq] at ok

theorem allm_low (large : 18≤k) (cases : t=12 ∧ w=3 ∨ t=13 ∧ w=1)
    (ok : endiveDigit (endiveDiff (2^(k+1-t)*2^t+(49*2^(k-6)+Y))
      (2^(k+1-t)*(2^w+1)))=true) : endiveDigit (Y%15)=true := by
  have eq : Y+2^(k+1-t)*(2^w+1) ≡ 2^(k+1-t)*2^t+(49*2^(k-6)+Y) [MOD 15] := by
    rw [show 2^(k-6)=2^(k+1-t)*2^(t-7) by
      rw [←pow_add,show k+1-t+(t-7)=k-6 by omega]]
    have base : 2^w+1 ≡ 2^t+49*2^(t-7) [MOD 15] := by
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    convert (base.mul_left (2^(k+1-t))).add_left Y using 1
    ring
  rwa [endive_diff eq] at ok

theorem allm_filter (cases : t=12 ∧ w=3 ∨ t=13 ∧ w=1) (large : 18≤k)
    (ok : xanNode l w t k (7*2^(k-2)+X) (49*2^(k-6)+Y)=true) (xp : X≤17) :
    7*X<8*(Y+1) ∧ 8*Y≤7*(X+1) ∧
    endiveDigit (endiveDiff (2^(((k-1)%4+3)%4)) (X+1))=true ∧
    endiveDigit (Y%15)=true := by
  simp only [xanNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨lo,hi⟩,high⟩,low⟩,_⟩ := ok
  have four : 7*2^(k-2)=112*2^(k-6) := by
    rw [show 112=(7:ℕ)*2^4 by decide,mul_assoc,←pow_add,show 4+(k-6)=k-2 by omega]
  have eight : 2^(k+2)=256*2^(k-6) := by
    rw [show 256=(2:ℕ)^8 by decide,←pow_add,show 8+(k-6)=k+2 by omega]
  rw [four,eight] at lo hi
  have big : 512≤2^(k-6) :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 9≤k-6)
  obtain ⟨a,b⟩ := allm_square big xp lo hi
  exact ⟨a,b,allm_high large high,allm_low large cases (low.resolve_left (by omega))⟩

theorem allm_step (cases : t=12 ∧ w=3 ∨ t=13 ∧ w=1) (large : 18≤k)
    (old : zabCenter k p n) (a0 : i∈[0,1]) (b0 : j∈[0,1])
    (ok : xanNode l w t (k+1) (2*p+i) (2*n+j)=true) :
    zabCenter (k+1) (2*p+i) (2*n+j) := by
  obtain ⟨x,y,rfl,rfl,z⟩ := old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a0 b0
  have bounds : x<9 ∧ y<8 := by unfold zabPair at z;omega
  have eqp : 2*(7*2^(k-2)+x)+i=7*2^(k+1-2)+(2*x+i) := by
    rw [show k+1-2=k-2+1 by omega,pow_succ];ring
  have eqn : 2*(49*2^(k-6)+y)+j=49*2^(k+1-6)+(2*y+j) := by
    rw [show k+1-6=k-6+1 by omega,pow_succ];ring
  rw [eqp,eqn] at ok
  obtain ⟨a,b,h,r⟩ := allm_filter cases (by omega : 18≤k+1) ok (by omega)
  refine ⟨2*x+i,2*y+j,eqp,eqn,?_⟩
  rw [show (k+1)%4=(k%4+1)%4 by omega]
  rw [Nat.add_sub_cancel] at h
  exact allm_table ⟨k%4,by omega⟩ ⟨x,bounds.1⟩ ⟨y,bounds.2⟩ z
    ⟨i,by omega⟩ ⟨j,by omega⟩ a b h r

#print axioms allm_table
#print axioms allm_square
#print axioms allm_high
#print axioms allm_low
#print axioms allm_filter
#print axioms allm_step

end FiveSeedForest
