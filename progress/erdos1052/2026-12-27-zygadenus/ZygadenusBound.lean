import ZygadenusResidue
import ZygadenusPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P Q W Z o N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem zyg_scale (bad : PoppyBad e d) (fac : e=p*r)
    (scale : 2*l+4*bayHeight d=e+u+4) (small : p*c<H*2^l) :
    4096*c^2*p<2^u*H^2*r := by
  have large := (quill_facts bad).2.2.1
  have miss := (quill_facts bad).2.2.2.2.1
  have cap : 12+l*2≤u+Nat.log 2 e := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  calc
    p*(4096*c^2*p) = 2^12*(p*c)^2 := by ring
    _ < 2^12*(H*2^l)^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left small (by decide)) (by positivity)
    _ = H^2*2^(12+l*2) := by rw [mul_pow,←pow_mul,pow_add];ring
    _ ≤ H^2*2^(u+Nat.log 2 e) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cap)
    _ ≤ H^2*(2^u*e) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
    _ = p*(2^u*H^2*r) := by rw [fac];ring

theorem zyg_gap (op : Odd (g*p)) (md : x ≡ y [MOD 8]) (lt : y+B<x+A)
    (cong : x+A ≡ y+B [MOD g*p]) : y+B+p*zygBeta g p A B≤x+A := by
  obtain ⟨n,hn,eq⟩ := hlsPrior_jade_difference lt cong.symm
  have hit : g*p*n+B ≡ A [MOD 8] := by
    apply md.symm.add_left_cancel
    rw [Nat.add_comm (g*p*n),←Nat.add_assoc,eq]
  exact (Nat.add_le_add_left (zyg_floor op hn hit) _).trans eq.le

theorem zyg_contra (bad : PoppyBad e d) (fac : e=p*r) (hp : 0<H)
    (record : ZygRecord e d g p u H V F Q) (test : ZygCheck g p r u H V F Q) :
    False := by
  obtain ⟨op,q,l,z,large,small,scale,mod,hz,info⟩ := record
  let A := if z=0 then F else 0
  let B := if z=0 then V else V+F
  have cm : H*q+A ≡ H*(1+2^u)+B [MOD g*p] := info.1
  have ne : H*q+A≠H*(1+2^u)+B := info.2.1
  have le : H*q+A≤H*(1+2^u)+B+H*q := info.2.2
  have ratio : 2^u*H^2*r≤4096*(zygBeta g p A B)^2*p := (test z hz).1
  have guard : H*(1+2^u)+B≤H*Q+A+p*zygBeta g p B A := (test z hz).2
  rcases lt_or_gt_of_ne ne with rev|fwd
  · have gap := zyg_gap op (mod.mul_left H).symm rev cm.symm
    have := Nat.mul_lt_mul_of_pos_left large hp
    omega
  have gap := zyg_gap op (mod.mul_left H) fwd cm
  have bound := Nat.mul_lt_mul_of_pos_left small hp
  exact ratio.not_gt (zyg_scale (c:=zygBeta g p A B) bad fac scale (by omega))

#print axioms zyg_scale
#print axioms zyg_gap
#print axioms zyg_contra

end FiveSeedForest
