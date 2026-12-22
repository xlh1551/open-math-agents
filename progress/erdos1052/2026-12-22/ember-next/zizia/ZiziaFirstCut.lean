import ZiziaFirstSum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W J K Q S Z : ℕ}

theorem zizia_first_cut (ix : Ivy D) (iy : Ivy Y) (vp : 4≤v) (kp : 1≤k)
    (vu : v+k<u) (vr : v%4=0) (kr : k%4=0) (ou : u%2=1)
    (co : c%2=1) (shape : t+1=2^k*c)
    (hd : 2^(u+v+k+4) ∣ Y+1+2^v*t)
    (exp : D+2^u+(2^u)^2 ≡ 2^v*t+2^u*2^v*t [MOD 2^(u+v+k+4)]) : False := by
  let G := 2^u*2^v*2^k
  let J := 2^u*2^v+2^u+1
  let K := 2^(u-(v+k))
  have gg : 2^(u+v+k)=G := by unfold G;rw [pow_add,pow_add]
  rw [pow_add _ (u+v+k),gg,show (2:ℕ)^4=16 by decide] at hd exp
  have vp' : 0<2^v := by positivity
  have rp : 1<2^k := one_lt_pow₀ (by decide) (by omega)
  have rt : 4≤2^k :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k by omega)
  have jt : J≤G := by
    unfold J G
    have up : 0<2^u := by positivity
    have z := Nat.le_mul_of_pos_right (2^u) vp'
    have := Nat.mul_le_mul_left (2^u*2^v) rt
    omega
  have cut : 2^v*2^k=2^(v+k-1+1) := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have rem : c ≡ 1 [MOD 16] := by
    obtain ⟨a,eq⟩ := hd
    have id : Y+1+2^v*2^k*c=2^v*2^k*(16*(2^u*a))+2^v := by
      rw [mul_assoc (2^v) (2^k) c,←shape,mul_add,mul_one,←add_assoc,eq]
      unfold G
      ring
    exact zizia_tail iy vp' rp cut co id
  have bk : 2^u=2^v*2^k*K := by
    unfold K
    rw [←pow_add,←pow_add,Nat.add_sub_of_le vu.le]
  have sum := zizia_sum exp hd.modEq_zero_nat shape rem (G:=G) (J:=J) rfl rfl bk
  have dx := oxal_window ix (u+v+k)
  have dy := oxal_window iy (u+v+k)
  rw [gg] at dx dy
  exact zizia_first (by unfold J;positivity) jt (nerine_fifteen ix) (nerine_fifteen iy)
    dx dy sum (zizia_rows vu vr kr ou rfl rfl rfl)

#print axioms zizia_first_cut

end FiveSeedForest
