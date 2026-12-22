import LotusHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure MeadowCenter (y A q : ℕ) : Prop where
  large : 64≤y
  above : y<q
  below : q≤2*y
  prime : q.Prime
  pos : 0<A
  top : A<16*primorial y*q
  base : 16*primorial y∣A
  next : q∣A+1

theorem meadow_center (large : 64≤y) (above : y<q) (below : q≤2*y)
    (pp : q.Prime) : ∃ A, MeadowCenter y A q := by
  have co : Nat.Coprime (16*primorial y) q := by
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    intro dv
    rcases pp.dvd_mul.mp dv with sm|pr
    · have := Nat.le_of_dvd (by decide : 0<16) sm
      omega
    exact (Nat.not_le.mpr above) (pp.dvd_primorial_iff.mp pr)
  have pos := primorial_pos y
  obtain ⟨A,top,base,ne,_⟩ := kerria_crt co (by omega) pp.pos
  have ap : 0<A := by have := Nat.le_of_dvd (Nat.succ_pos A) ne;omega
  exact ⟨A,large,above,below,pp,ap,top,base,ne⟩

theorem meadow_size (c : MeadowCenter y A q) : 16*y≤A := by
  have := Nat.le_of_dvd c.pos c.base
  have := le_primorial_self (n:=y)
  omega

theorem meadow_unbounded (N : ℕ) : ∃ y A q : ℕ, N<y ∧ MeadowCenter y A q := by
  obtain ⟨q,lo,pp⟩ := Nat.exists_infinite_primes (N+65)
  obtain ⟨A,c⟩ := meadow_center (y:=q-1) (by omega) (by omega) (by omega) pp
  exact ⟨q-1,A,q,by omega,c⟩

#print axioms meadow_center
#print axioms meadow_size
#print axioms meadow_unbounded

end FiveSeedForest
