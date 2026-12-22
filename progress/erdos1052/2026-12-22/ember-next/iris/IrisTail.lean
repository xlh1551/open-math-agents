import IrisParent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_pow (phase : h%12=5) : (2:ℕ)^h%91=32 := by
  have eq := Nat.mod_add_div h 12
  rw [phase] at eq
  rw [←eq,pow_add,pow_mul]
  exact (((by decide : (2:ℕ)^12 ≡ 1 [MOD 91]).pow (h/12)).mul_left (2^5)).trans
    (by rw [one_pow,mul_one])

theorem iris_tail (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀x∈F.leaves,x=m) (path : ∀x∈F.nodes,(F.kids x).card≤1)
    (prime : ∀x∈F.nodes,Nat.Prime x) (root : F.value%5=1)
    (pm : p∈F.nodes) (eq : F.value+L=2^a*p) (small : L<2^a)
    (lab : p+15=8*2^h) (phase : h%12=5) : 4096*L≤136*2^a := by
  by_contra! bad
  obtain ⟨z,b,T,v,zm,ze,zp,ts,shift,rem,mod4⟩ :=
    iris_parent F mm single path prime root pm eq small (by omega)
  have cap : v<9 := by
    by_contra! ge
    have pw := Nat.mul_le_mul_right (2^b) (Nat.pow_le_pow_right (by decide : 0<2) ge)
    rw [←shift] at pw
    omega
  have md := iris_pow phase
  have val : v=5 := by
    by_contra ne
    rw [show v=1 by omega,pow_one] at ze
    have dl : 13∣z := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) (prime z zm)).mp dl
    omega
  rw [val,show (2:ℕ)^5=32 by decide] at ze shift
  obtain ⟨y,c,U,w,ym,ye,_,us,shift',rem',mod4'⟩ :=
    iris_parent F mm single path prime root zm zp ts (by omega)
  have one : w=1 := by
    by_contra ne
    have pw := Nat.mul_le_mul_right (2^c)
      (Nat.pow_le_pow_right (by decide : 0<2) (show 5≤w by omega))
    rw [←shift'] at pw
    omega
  rw [one,pow_one] at ye
  have dl : 7∣y := by omega
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) (prime y ym)).mp dl
  omega

#print axioms iris_pow
#print axioms iris_tail

end FiveSeedForest
