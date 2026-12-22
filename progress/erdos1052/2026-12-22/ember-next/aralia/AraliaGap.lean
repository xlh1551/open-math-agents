import AraliaBits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- R is the complement of D in a block of l bits. The variable f measures
the overlap of the square with the modulus after removing 2^u. -/
structure AraliaData (j u l f D R q : ℕ) : Prop where
  eq : 2^u*D^2+q*D+1=q*2^j
  comp : D+R=2^l
  odd : R%2=1
  pos : 0<D
  low : 0<u
  small : 2*q≤2^u
  width : j+f=u+2*l

theorem aralia_gap (H : AraliaData j u l f D R q)
    (dv : 2^c∣D+T) (cap : D+T≤2^l) (pos : 0<T) (hi : T<2^(a+1)) :
    min j (u+2*c)<u+l+a+2 := by
  have bp := Nat.pow_le_pow_right (by decide : 0<2) H.low
  have dp := H.pos
  have small := H.small
  have gt : q*D+1<2^u*T*(2*D+T) := by
    have le := Nat.le_mul_of_pos_right (2^u) pos
    have p := Nat.mul_le_mul_right D small
    have p2 := Nat.mul_le_mul_right D le
    have r := Nat.mul_le_mul_right D bp
    have r2 := Nat.mul_le_mul_right T le
    nlinarith only [p,p2,r,r2,dp,Nat.zero_le (2^u*T)]
  have upper : 2^u*T*(2*D+T)<2^(u+l+a+2) := by
    calc
      _ < 2^u*2^(a+1)*2^(l+1) := Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hi (by positivity)) (by rw [pow_succ];omega) (by omega)
      _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  have id : q*2^j+(2^u*T*(2*D+T)-(q*D+1))=2^u*(D+T)^2 := by
    rw [←H.eq,add_assoc (2^u*D^2),add_assoc (2^u*D^2),Nat.add_sub_of_le gt.le]
    ring
  have dl := dvd_mul_of_dvd_right (pow_dvd_pow 2 (min_le_left j (u+2*c))) q
  have dr : 2^min j (u+2*c)∣2^u*(D+T)^2 := by
    apply dvd_trans (pow_dvd_pow 2 (min_le_right _ _))
    rw [pow_add,mul_comm 2 c,pow_mul]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd dv 2)
  rw [←id] at dr
  have bd := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) ((Nat.dvd_add_iff_right dl).mpr dr)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)

theorem aralia_tail (H : AraliaData j u l f D R q)
    (cp : 0<c) (cl : c≤l) :
    let T := R%2^c
    let a := Nat.log 2 T
    T%2=1 ∧ 2^a≤T ∧ T<2^(a+1) ∧ a<c ∧ l-a≤max (f+1) (2*(l-c)+1) := by
  let T := R%2^c
  let a := Nat.log 2 T
  have odd : T%2=1 := by unfold T;rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 cp.ne'),H.odd]
  have pos : 0<T := by omega
  have lo : 2^a≤T := Nat.pow_log_le_self 2 pos.ne'
  have hi : T<2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lt : a<c := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (lo.trans_lt (Nat.mod_lt _ (by positivity)))
  refine ⟨odd,lo,hi,lt,?_⟩
  have comp := H.comp
  have tr : T≤R := Nat.mod_le _ _
  have dv : 2^c∣D+T := by
    have main : 2^c∣D+R := comp.symm ▸ pow_dvd_pow 2 cl
    have e : 2^c*(R/2^c)+T=R := Nat.div_add_mod _ _
    have link : D+R=2^c*(R/2^c)+(D+T) := by omega
    rw [link] at main
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr main
  have := aralia_gap H dv (by omega) pos hi
  have := H.width
  change l-a≤max (f+1) (2*(l-c)+1)
  omega

#print axioms aralia_gap
#print axioms aralia_tail

end FiveSeedForest
