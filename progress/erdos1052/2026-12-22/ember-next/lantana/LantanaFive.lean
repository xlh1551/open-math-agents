import LantanaExclude

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_mod (k : ℕ) : 2^k ≡ 2^(k%4) [MOD 5] := by
  have h := (show 2^4 ≡ 1 [MOD 5] by decide).pow (k/4)
  rw [←pow_mul,one_pow] at h
  have r := h.mul_right (2^(k%4))
  rwa [←pow_add,one_mul,Nat.div_add_mod] at r

theorem lantana_five (n L w : ℕ) (odd : n%2=1)
    (hit : 2^(n+L)+2^L+2^w ≡ 2^(2*n+w) [MOD 5]) :
    (n%4=1 ∧ L%4=w%4) ∨ (n%4=3 ∧ L%4=(w+1)%4) := by
  have h := ((((lantana_mod (n+L)).add (lantana_mod L)).add
    (lantana_mod w)).symm.trans hit).trans (lantana_mod (2*n+w))
  rw [Nat.add_mod n L,show (2*n+w)%4=(2*(n%4)+w%4)%4 by omega] at h
  have tab : ∀ a<4, ∀ b<4, ∀ c<4, a%2≠1 ∨
      (2^((a+b)%4)+2^b+2^c)%5 ≠ 2^((2*a+c)%4)%5 ∨
      (a=1 ∧ b=c) ∨ (a=3 ∧ b=(c+1)%4) := by
      intro a ha b hb c hc
      interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
  have := tab (n%4) (by omega) (L%4) (by omega) (w%4) (by omega)
  unfold Nat.ModEq at h
  omega

theorem lantana_sign (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD 5]) (cc : C=2^w)
    (form : q=1+2^u+2^r*C+2^(r/2+(u+3)/2))
    (fac : e=p*r) (cl : p%8=3) (orr : Odd r) :
    (r%4=1 ∧ (r/2+(u+3)/2)%4=(r+w)%4) ∨
    (r%4=3 ∧ (r/2+(u+3)/2)%4=(r+w+1)%4) := by
  let n := p/2*r
  let L := r/2+(u+3)/2
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have rr := Nat.odd_iff.mp orr
  have nr : n%4=r%4 := by
    unfold n
    rw [Nat.mul_mod,show p/2%4=1 by omega,one_mul,Nat.mod_mod]
  have mid := kalmia_half op orr fac
  have er : e=2*n+r := by
    have := Nat.odd_iff.mp odd
    unfold n;omega
  have hit := kalmia_partner H odd dm
  rw [form,cc,←pow_add,←pow_add,←pow_add] at hit
  have rel : 2^(n+L)+2^L+2^(r+w) ≡ 2^(2*n+(r+w)) [MOD 5] := by
    apply Nat.ModEq.add_left_cancel' (1+2^u)
    rw [show 2*n+(r+w)=e+w by omega,
      show n+L=e/2+(u+3)/2 by unfold n L;omega]
    unfold L
    convert hit using 1
    ring
  have := lantana_five n L (r+w) (by omega) rel
  rw [nr] at this
  exact this

#print axioms lantana_mod
#print axioms lantana_five
#print axioms lantana_sign

end FiveSeedForest
