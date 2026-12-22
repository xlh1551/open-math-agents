import GorseWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem gorse_transfer (inv : q*d ≡ 1 [MOD 2^w])
    (md : q+e*k ≡ C [MOD 2^w]) (res : A*e ≡ c [MOD 2^w])
    (large : A*C≤c*k) : 2^w∣(c*k-A*C)*d+A := by
  have mul := md.mul_left A
  rw [mul_add,←mul_assoc A e k] at mul
  have eq := ((res.symm.mul_right k).add_left (A*q)).trans mul
  have zero : A*q+(c*k-A*C) ≡ 0 [MOD 2^w] := by
    apply Nat.ModEq.add_right_cancel' (A*C)
    rw [add_assoc,Nat.sub_add_cancel large,zero_add]
    exact eq
  have aux := zero.mul_right d
  rw [add_mul,zero_mul,add_comm,mul_assoc A] at aux
  have val := inv.mul_left A
  rw [mul_one] at val
  exact Nat.modEq_zero_iff_dvd.mp ((val.symm.add_left _).trans aux)

theorem gorse_size (H : PeonyLower e d j h u q)
    (wu : w≤u) (md : q+e*k ≡ C [MOD 2^w]) (res : A*e ≡ c [MOD 2^w])
    (large : (C+2)*A≤c*k) (pos : 0<A) (cp : 0<C) (low : c≤2^L)
    (ku : k≤2^(u-Nat.log 2 e+1)) :
    ∃ Q : ℕ, 2*A≤Q ∧ Q<2^(u-Nat.log 2 e+L+1) ∧ 2^w∣Q*d+A := by
  have inv := (iris_inverse H).of_dvd (pow_dvd_pow 2 wu)
  rw [add_mul,mul_comm C A] at large
  have p : 0<A*C := Nat.mul_pos pos cp
  have fit := Nat.mul_le_mul low ku
  rw [←pow_add,show L+(u-Nat.log 2 e+1)=u-Nat.log 2 e+L+1 by omega] at fit
  exact ⟨c*k-A*C,by omega,by omega,gorse_transfer inv md res (by omega)⟩

theorem gorse_apply (path : QuillPath d) (legal : Ivy (d-1)) (eight : d%8=1)
    (odd : A%2=1) (pos : 0<Nat.log 2 e) (dist : Nat.log 2 e≤u)
    (wide : Nat.log 2 e≤2*w)
    (data : ∃ Q : ℕ, 2*A≤Q ∧ Q<2^(u-Nat.log 2 e+L+1) ∧ 2^w∣Q*d+A) :
    5*Nat.log 2 e+18*Nat.log 2 (Nat.log 2 e)≤5*(u+L)+455 := by
  obtain ⟨Q,gt,cap,hit⟩ := data
  have bound := gorse_bound path legal eight odd gt cap hit
  have := quinoa_log bound pos wide
  omega

#print axioms gorse_transfer
#print axioms gorse_size
#print axioms gorse_apply

end FiveSeedForest
