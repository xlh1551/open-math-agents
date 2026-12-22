import DaffodilRoot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem daffodil_gap (H : DaffodilData j u l f D R q B k)
    (large : 4*f+3<l) (half : l<2*c) (cl : c≤l)
    (dv : 2^c∣D+T) (cap : D+T≤2^l) (pos : 0<T) (hi : T<2^(a+1)) :
    min j (u+2*c)<u+l+a+2 := by
  have mt := daffodil_step H large half cl dv cap pos
  have gt : q*D+k<2^u*T*(2*D+T) := by
    have dk : k<2^u*T*D := by
      have dp := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : f≤l-f-1)).trans H.floor
      apply H.cap.trans_lt
      rw [two_mul,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le mt dp H.pos
    have qd := Nat.mul_le_mul_right D (H.small.trans mt.le)
    nlinarith only [qd,dk,Nat.zero_le (2^u*T*T)]
  have upper : 2^u*T*(2*D+T)<2^(u+l+a+2) := by
    calc
      _ < 2^u*2^(a+1)*2^(l+1) := Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hi (by positivity)) (by rw [pow_succ];omega) (by omega)
      _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  have id : B*2^j+(2^u*T*(2*D+T)-(q*D+k))=2^u*(D+T)^2 := by
    rw [←H.eq,add_assoc (2^u*D^2),add_assoc (2^u*D^2),Nat.add_sub_of_le gt.le]
    ring
  have dl := dvd_mul_of_dvd_right (pow_dvd_pow 2 (min_le_left j (u+2*c))) B
  have dr : 2^min j (u+2*c)∣2^u*(D+T)^2 := by
    apply dvd_trans (pow_dvd_pow 2 (min_le_right _ _))
    rw [pow_add,mul_comm 2 c,pow_mul]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd dv 2)
  rw [←id] at dr
  have bd := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) ((Nat.dvd_add_iff_right dl).mpr dr)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)


theorem daffodil_tail (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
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
  by_cases half : l<2*c
  · have := daffodil_gap H large half cl dv (by omega) pos hi
    have := H.width
    change l-a≤max (f+1) (2*(l-c)+1)
    omega
  have := H.width
  change l-a≤max (f+1) (2*(l-c)+1)
  omega

#print axioms daffodil_gap
#print axioms daffodil_tail

end FiveSeedForest
