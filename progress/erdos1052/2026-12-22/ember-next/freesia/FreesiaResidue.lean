import ElderResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {r : ℤ}

theorem freesia_residue (H : PeonyLower e d j h u q)
    (hu : u=2*v+1) (odd : Odd e) (dm : d ≡ 1 [MOD e])
    (res : (2:ℤ)^(e/2) ≡ r [ZMOD e]) :
    (q:ℤ) ≡ 1+2*(2^v-r)^2 [ZMOD e] := by
  have side : KalmiaSide e d j h u q 1 := Or.inl ⟨rfl,H⟩
  have link := Int.natCast_modEq_iff.mpr (kalmia_partner side odd dm)
  push_cast at link
  have oe := Nat.odd_iff.mp odd
  have pw : (2:ℤ)^e=2*((2:ℤ)^(e/2))^2 := by
    rw [←pow_mul,←pow_succ',show e/2*2+1=e by omega]
  have pow2 : (2:ℤ)^u=2*(2^v)^2 := by rw [hu,pow_succ',mul_comm 2 v,pow_mul]
  have lt := (res.mul_right (2^((u+3)/2))).add_right (q:ℤ)
  have rt := ((res.pow 2).mul_left 2).add_left (1+2^u)
  rw [pw,mul_one] at link
  have id := lt.symm.trans (link.trans rt)
  rw [show (u+3)/2=v+2 by omega,pow_add,pow2] at id
  apply Int.ModEq.add_left_cancel' (r*(2^v*2^2))
  convert id using 1
  ring

theorem freesia_size (large : 524599≤e) (lt : 2*v+1<Nat.log 2 e) (sm : |r|≤180) :
    (1:ℤ)+2*(2^v-r)^2<e := by
  obtain ⟨lo,hi⟩ := abs_le.mp sm
  have pos : (0:ℤ)≤2^v := by positivity
  by_cases l : v≤8
  · have bd : (2:ℤ)^v≤256 := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) l
    have : (1:ℤ)+2*(2^v-r)^2≤380193 := by nlinarith
    omega
  have big : (512:ℤ)≤2^v := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 9≤v by omega)
  have le := (Nat.pow_le_pow_right (by decide : 0<2) lt).trans
    (Nat.pow_log_le_self 2 (show e≠0 by omega))
  have bound : (2:ℤ)^(2*v+1+1)≤e := by exact_mod_cast le
  rw [pow_succ,pow_succ,mul_comm 2 v,pow_mul] at bound
  have aux : ((2:ℤ)^v-r)^2≤(2^v+180)^2 := by nlinarith
  nlinarith only [aux,big,bound]

theorem freesia_eq (large : 524599≤e) (lt : 2*v+1<Nat.log 2 e) (sm : |r|≤180)
    (res : (q:ℤ) ≡ 1+2*(2^v-r)^2 [ZMOD e]) (small : q<e) :
    (q:ℤ)=1+2*(2^v-r)^2 := by
  unfold Int.ModEq at res
  rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast small),
    Int.emod_eq_of_lt (by positivity) (freesia_size large lt sm)] at res

#print axioms freesia_residue
#print axioms freesia_size
#print axioms freesia_eq

end FiveSeedForest
