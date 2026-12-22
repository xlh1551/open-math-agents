import AconiteLeading

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aconite_d (H : Aconite D Y p w u v t n z) (nu : n<u) :
    ∃ b, D+(2^n-z+1)=2^n*(2*b+1) := by
  have r := H.root.of_dvd (pow_dvd_pow 2 (show n+1≤w by have := H.le;omega))
  have even := H.even
  have odd : Odd (D+1) := Nat.odd_iff.mpr (by omega)
  have zero := (pow_dvd_pow 2 (show n+1≤u by omega)).modEq_zero_nat
  have md : D ≡ 2^v*t [MOD 2^(n+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right _).symm
    apply Nat.ModEq.add_right_cancel zero
    rwa [add_zero]
  have hi := H.hi
  have val := H.form
  have mul : 2^v*t<2^(n+1) := by rw [pow_succ];omega
  have read : D%2^(n+1)=2^v*t := by rw [show D%2^(n+1)=(2^v*t)%2^(n+1) from md,Nat.mod_eq_of_lt mul]
  have eq := Nat.mod_add_div D (2^(n+1))
  rw [read] at eq
  generalize D/2^(n+1)=b at eq
  rw [pow_succ,mul_assoc] at eq
  exact ⟨b,by rw [mul_add,mul_one];omega⟩

theorem aconite_width (H : Aconite D Y p w u v t n z) : u≤n := by
  by_contra! nu
  obtain ⟨k,kp,kn,lb,ub,lead⟩ := aconite_gap H nu
  obtain ⟨b,id⟩ := aconite_d H nu
  have one := aconite_run H.legal (by omega : k<n) (by omega : 2^k<2^n-z+1) (by omega) id
  have hi := H.hi
  have lo := H.lo
  have pw : 2^n=2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  obtain ⟨gl,gt⟩ := aconite_square (Nat.sub_add_cancel hi.le) lead ub (by omega)
    (one_lt_pow₀ (by decide) (by omega))
  rw [show 2*2^k*2^n=2^(k+1+n) by rw [pow_add _ (k+1),pow_succ']] at gl gt
  have room := H.room
  have dvd : 2^(2*n+1)∣4*2^w*Y := by
    rw [show 4=2^2 by decide,←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  obtain ⟨a,eq⟩ := dvd
  rw [pow_succ,mul_assoc (2^(2*n)) 2 a] at eq
  have run : p+( (2^n)^2-z^2+1)=2^(2*n)*(2*a+1) := by
    have e := H.next
    have zt := Nat.pow_le_pow_left hi.le 2
    rw [mul_add _ _ 1,mul_one]
    rw [show 2^(2*n)=(2^n)^2 by rw [mul_comm 2 n,pow_mul]] at eq ⊢
    omega
  have two := aconite_run H.ip (by omega : k+1+n<2*n) gl gt run
  omega

#print axioms aconite_d
#print axioms aconite_width

end FiveSeedForest
