import CornusBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def dphT (a : ℕ) := 2^a*(2*(2^a)^2+2*2^a-1)+1
def dphU (a : ℕ) := 2^a*((2^a)^2+2*2^a)
def dphB (d a i : ℕ) :=
  2^i*dphT a-(jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i)+1)
def dphV (q m a i : ℕ) :=
  2^i*dphU a-(jsnBottom q m (3*a+2+i)+1)

theorem dph_bounds (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i)+1+dphB d a i=2^i*dphT a ∧
    jsnBottom q m (3*a+2+i)+1+dphV q m a i=2^i*dphU a ∧
    dphB d a i<2^i ∧ dphV q m a i<2^i := by
  have sz := R.size
  obtain ⟨top,bot⟩ := crn_square R (le_refl a) (by omega)
  rw [show 2*a+1+a=3*a+1 by omega] at top
  rw [show 2*a+2+a=3*a+2 by omega] at bot
  have pos : 0<(2:ℕ)^i := by positivity
  have tc : jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i)/2^i=
      jsnTop d (bayWidth d) (bayHeight d) (3*a+1) := by
    unfold jsnTop
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(3*a+1+i)+i=bayWidth d-bayHeight d-(3*a+1) by omega]
  have bc : jsnBottom q m (3*a+2+i)/2^i=jsnBottom q m (3*a+2) := by
    unfold jsnBottom
    rw [Nat.div_div_eq_div_mul,←pow_add,show m-(3*a+2+i)+i=m-(3*a+2) by omega]
  obtain ⟨tl,th⟩ := nerine_floor (jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i)) pos
  obtain ⟨bl,bh⟩ := nerine_floor (jsnBottom q m (3*a+2+i)) pos
  rw [tc,mul_comm _ (2^i)] at tl
  rw [tc,mul_comm _ (2^i),mul_add,mul_one] at th
  rw [bc,mul_comm _ (2^i)] at bl
  rw [bc,mul_comm _ (2^i),mul_add,mul_one] at bh
  unfold dphB dphV dphT dphU
  rw [←top,←bot,mul_add (2^i) (jsnTop _ _ _ _),mul_one,
    mul_add (2^i) (jsnBottom _ _ _),mul_one]
  omega

theorem dph_init (R : BtlRun e d u g m t f x q a) :
    dphB d a 0=0 ∧ dphV q m a 0=0 := by
  have endp := (crn_endpoint R).1
  obtain ⟨_,_,b,v⟩ := dph_bounds R (by omega : 3*a+2+0≤m)
  rw [pow_zero] at b v
  omega

theorem dph_repr (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i)+1+dphB d a i=2^i*dphT a ∧
    jsnBottom q m (3*a+2+i)+1+dphV q m a i=2^i*dphU a ∧
    pavY d m (3*a+2+i)+1+dphV q m a i=2^(2*a+1+i)*(8*((d-1)/2^u)+1) := by
  obtain ⟨top,bot,_⟩ := dph_bounds R deep
  refine ⟨top,bot,?_⟩
  have eq := (btl_survive R).2.1
  have shift := crn_shift R (by omega) deep
  rw [show 3*a+2+i-2=3*a+i by omega,
    show 3*a+2+i+1-t=2*a+1+i+3 by omega,pow_add _ (2*a+1+i) 3,
    show (2:ℕ)^3=8 by decide,mul_assoc] at shift
  have power : 2^i*dphU a=2^(3*a+i)+2^(2*a+1+i) := by
    rw [dphU,show 3*a+i=a*3+i by omega,show 2*a+1+i=a*2+1+i by omega,
      pow_add 2 (a*3) i,pow_add 2 (a*2+1) i,pow_succ 2 (a*2),pow_mul,pow_mul]
    ring
  rw [power] at bot
  rw [mul_add,mul_one]
  omega

theorem dph_bits (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+(i+1)≤m) :
    (dphB d a (i+1)=2*dphB d a i ∨ dphB d a (i+1)=2*dphB d a i+1) ∧
    (dphV q m a (i+1)=2*dphV q m a i ∨ dphV q m a (i+1)=2*dphV q m a i+1) := by
  have sz := R.size
  obtain ⟨tl,bl,_⟩ := dph_bounds R (by omega : 3*a+2+i≤m)
  obtain ⟨th,bh,_⟩ := dph_bounds R deep
  rw [pow_succ' 2 i,mul_assoc,←add_assoc (3*a+1) i 1] at th
  rw [pow_succ' 2 i,mul_assoc,←add_assoc (3*a+2) i 1] at bh
  obtain ⟨b,bb,bit⟩ := jsn_child (y:=2^bayWidth d-d)
    (show 3*a+1+i+1≤bayWidth d-bayHeight d by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) (3*a+1+i)+b at bit
  obtain ⟨v,vv,low⟩ := jsn_child (y:=q-1) (show 3*a+2+i+1≤m by omega)
  change jsnBottom q m (3*a+2+i+1)=2*jsnBottom q m (3*a+2+i)+v at low
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb vv
  omega

theorem dph_match (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+k≤m)
    (hit : dphB d a k=dphV q m a k) (le : i≤k) : dphB d a i=dphV q m a i := by
  induction k,le using Nat.le_induction with
  | base => exact hit
  | succ k le ih =>
    obtain ⟨one,two⟩ := dph_bits R deep
    exact ih (by omega) (by omega)

theorem dph_small (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m)
    (base : dphB d a 3=0) (lo : 3 ≤ i) : 8*(dphB d a i+1)≤2^i := by
  induction i,lo using Nat.le_induction with
  | base => rw [base];decide
  | succ i lo ih =>
    have prev := ih (by omega)
    have next := (dph_bits R deep).1
    rw [pow_succ']
    omega

#print axioms dph_bounds
#print axioms dph_init
#print axioms dph_repr
#print axioms dph_bits
#print axioms dph_match
#print axioms dph_small

end FiveSeedForest
