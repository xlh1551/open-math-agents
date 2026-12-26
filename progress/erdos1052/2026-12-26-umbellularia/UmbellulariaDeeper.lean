import UmbellulariaExclusion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umb_shift16 (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (eq : jsnBottom q m t=2^(t-2)+r) :
    (pavY d m t+2)%16=r%16 := by
  have off := H.offset
  have ux := H.ux
  have ou := H.ou
  have fm : f%8=1 := by
    have dv : 8∣2^e := pow_dvd_pow 2 (by have := H.large;omega : 3≤e)
    have mod := congrArg (· % 8) H.main.df
    rw [Nat.mul_mod,H.eight,one_mul,Nat.mod_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv] at mod
    exact mod
  have sh := nerine_shift H.main (show j-x=m-t+1 by omega)
  rw [pow_one] at sh
  have div : 8∣2^(x+1) := pow_dvd_pow 2 (by have := H.room;omega : 3≤x+1)
  have mul : 16∣2^(t-2) := pow_dvd_pow 2 (by omega : 4≤t-2)
  unfold pavY
  unfold jsnBottom at eq
  omega

theorem umb_jump (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (eq : jsnBottom q m t=2^(t-2)+r) (lo : 2≤r) : 114≤r := by
  have sh := spn_shift H tp
  rw [er,show (2:ℕ)^3=8 by decide,eq] at sh
  have cm := nerine_cycle (t-2)
  rw [show (t-2)%4=0 by omega,pow_zero] at cm
  have digit := nerine_prefix H.band.legal (m-t+4)
  rw [pow_add,←Nat.div_div_eq_div_mul,show (2:ℕ)^4=16 by decide] at digit
  have hi := umb_shift16 H tp eq
  have md : pavY d m t%15=(r+6)%15 := by omega
  change pavY d m t/16%15=0 ∨ pavY d m t/16%15=1 ∨
    pavY d m t/16%15=3 ∨ pavY d m t/16%15=7 at digit
  clear sh cm eq
  omega

theorem umb_deeper (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (t-6)≠2^(t-6) := by
  intro head
  have mt : t≤m := by have := H.offset;have := H.ou;omega
  have fit := (nym_data bad H).2.1
  obtain ⟨r,eq,small⟩ := spn_above (D:=2^bayWidth d-d) (l:=bayWidth d-bayHeight d)
    head (by omega : t-6≤t-1) (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)+r at eq
  rw [show t-1-(t-6)=5 by omega,show (2:ℕ)^5=32 by decide] at small
  have line := (spn_start bad H head tp (by omega) (by omega)).1
  have sum := pav_sum bad H (show t-1≤m by omega)
  rw [eq,pow_succ' 2 (t-1)] at sum
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have bot : jsnBottom q m t=2^(t-2)+r := by omega
  have lo : 2≤r := by
    by_contra! low
    obtain ⟨b,bb,bit⟩ := jsn_child (y:=2^bayWidth d-d)
      (show t-2+1≤bayWidth d-bayHeight d by omega)
    change jsnTop d (bayWidth d) (bayHeight d) (t-2+1)=
      2*jsnTop d (bayWidth d) (bayHeight d) (t-2)+b at bit
    rw [show t-2+1=t-1 by omega,eq] at bit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    exact umb_exclude bad H tp tr er (by omega)
  have jump := umb_jump H tp tr er bot lo
  omega

#print axioms umb_shift16
#print axioms umb_jump
#print axioms umb_deeper

end FiveSeedForest
