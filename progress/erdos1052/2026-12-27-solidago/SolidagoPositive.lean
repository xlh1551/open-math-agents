import SolidagoRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y Z a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sld_lower (om : Odd m) (even : 2∣T) (W L : ℤ) :
    sldForm m T m W L ≠ 0 := by
  have mn : (m:ZMod 2)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    have := Nat.odd_iff.mp om
    omega
  have tn : (T:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr even
  intro eq
  have cast := congrArg (fun x : ℤ => (x:ZMod 2)) eq
  change (sldForm m T m W L:ZMod 2)=0 at cast
  unfold sldForm at cast
  push_cast at cast
  rw [tn,zero_mul,sub_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at cast
  exact pow_ne_zero m mn cast

theorem sld_upper_le (tp : 4≤T) (gt : g≤T) (hl : H≤C) (cap : 4*a<m*C) :
    ((m*C:ℕ):ℤ)≤sldL m g C H T a b := by
  have poly : 1+T+T≤T^2 := by nlinarith
  have bound := Nat.mul_le_mul_left (m*C) poly
  have wr := Nat.mul_le_mul_right T (Nat.mul_le_mul_left m hl)
  have ar := Nat.mul_le_mul gt cap.le
  have le : m*C+(m*H*T+4*g*a)≤m*C*T^2+4*g*b := by
    nlinarith only [bound,wr,ar,Nat.zero_le (4*g*b)]
  unfold sldL
  omega

theorem sld_seq_nonneg {J W L : ℤ} (jp : 0≤J) (wp : 0≤W) (lp : 0≤L) (i : ℕ) :
    0≤sldSeq J W L i := by
  refine sld_induct (P:=fun n => 0≤sldSeq J W L n) ?_ ?_ ?_ i
  · norm_num [sldSeq]
  · simpa only [sldSeq] using wp
  intro n ih ih'
  rw [sld_seq_step]
  exact add_nonneg (mul_nonneg wp ih') (mul_nonneg (mul_nonneg jp lp) ih)

theorem sld_upper {T J W L : ℤ} (om : Odd m) (tp : 4≤T)
    (jp : 0<J) (wp : 0≤W) (jl : J≤L) : sldForm m T J W L ≠ 0 := by
  have lp := jp.trans_le jl
  have seq := sld_seq_nonneg jp.le wp lp.le m
  have lt : L^m<T^2*L^m :=
    lt_mul_of_one_lt_left (pow_pos lp m) (by nlinarith)
  have le : J^m≤L^m := pow_le_pow_left₀ jp.le jl m
  apply ne_of_lt
  unfold sldForm
  rw [om.neg_pow]
  linarith only [le,lt,mul_nonneg (show 0≤T by omega) seq]

theorem sld_positive (om : Odd m) (tp : 4≤T) (even : 2∣T) (gt : g≤T)
    (hh : H≤2^u) (alt : C=1 ∨ C=2^u) (cap : C=2^u → 4*a<m*C) :
    0<sldDelta m g C H T a b := by
  unfold sldDelta
  apply Int.natAbs_pos.mpr
  rcases alt with low|high
  · rw [low,mul_one]
    exact sld_lower om even _ _
  have le := sld_upper_le (b:=b) tp gt (show H≤C by omega) (cap high)
  have pos := cap high
  exact sld_upper om (by omega) (by omega) (by positivity) le

#print axioms sld_lower
#print axioms sld_upper_le
#print axioms sld_seq_nonneg
#print axioms sld_upper
#print axioms sld_positive

end FiveSeedForest
