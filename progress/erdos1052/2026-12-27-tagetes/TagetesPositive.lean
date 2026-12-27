import TagetesLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C H T a b e g i j m p r u : ℕ}

theorem tgt_upper_le (em : Even m) (tp : 4≤T) (gt : g≤T) (hl : H≤C) (cap : 4*a<m*C) :
    ((tgtK m*C:ℕ):ℤ)+((tgtK m*H:ℕ):ℤ)≤tgtL m g C H T a b i := by
  obtain ⟨rel,fp,_⟩ := tgt_norm em
  have kg : tgtF m*a<tgtK m*C := by
    have aux := Nat.mul_lt_mul_of_pos_left cap fp
    rw [←mul_assoc,←mul_assoc (tgtF m) m C,mul_comm (tgtF m) m,rel] at aux
    linarith only [aux]
  have poly : 2+T+T≤T^2 := by nlinarith
  have bound := Nat.mul_le_mul_left (tgtK m*C) poly
  have kh := Nat.mul_le_mul_left (tgtK m) hl
  have wr := Nat.mul_le_mul_right T kh
  have ar := Nat.mul_le_mul gt kg.le
  have le : tgtK m*C+tgtK m*H+tgtK m*H*T+tgtF m*g*a≤tgtK m*C*T^2+tgtF m*g*b := by
    linarith only [bound,kh,wr,ar,Nat.zero_le (tgtF m*g*b)]
  unfold tgtL tgtSign
  split <;> omega

theorem tgt_seq_le {J W L : ℤ} (jp : 0≤J) (wp : 0≤W) (jl : J+W≤L) (n : ℕ) :
    sldSeq J W L n≤2*L^n := by
  have lp : 0≤L := by omega
  refine sld_induct (P:=fun i => sldSeq J W L i≤2*L^i) ?_ ?_ ?_ n
  · norm_num [sldSeq]
  · rw [show sldSeq J W L 1=W by rfl,pow_one]
    omega
  intro i ih ih'
  have high := mul_le_mul_of_nonneg_right jl (mul_nonneg lp (pow_nonneg lp i))
  have first := mul_le_mul_of_nonneg_left ih' wp
  have second := mul_le_mul_of_nonneg_left ih (mul_nonneg jp lp)
  rw [sld_seq_step,pow_succ,pow_succ]
  rw [pow_succ] at first
  linarith only [first,second,high]

theorem tgt_upper {J W L : ℤ} (em : Even m) (tp : 4≤T)
    (jp : 0<J) (wp : 0≤W) (jl : J+W≤L) :
    sldForm m (tgtSign j T) J W L ≠ 0 := by
  have lp : 0<L := by omega
  have lo := sld_seq_nonneg jp.le wp lp.le m
  have hi := tgt_seq_le jp.le wp jl m
  have tp' : (4:ℤ)≤T := by omega
  have cmp : 2*(T:ℤ)≤(T:ℤ)^2 := by nlinarith
  have lim : tgtSign j T≤T := by unfold tgtSign;split <;> omega
  have sqr : (tgtSign j T)^2=(T:ℤ)^2 := by unfold tgtSign;split <;> simp
  have step := mul_le_mul_of_nonneg_right lim lo
  have step' := mul_le_mul_of_nonneg_left hi (show (0:ℤ)≤T by omega)
  have step'' := mul_le_mul_of_nonneg_right cmp (pow_pos lp m).le
  apply ne_of_gt
  unfold sldForm
  rw [em.neg_pow,sqr]
  linarith only [step,step',step'',pow_pos jp m]

theorem tgt_positive (fac : e=p*r) (res : e%6=1) (gap : r=m*p+g)
    (ml : 4≤m) (em : Even m) (rows : ¬8∣m ∨ m=8 ∨ m=16 ∨ m=24)
    (gp : 0<g) (tt : T=2^((m+g-1)/2)) (tp : 4≤T) (gt : g≤T)
    (hh : H≤2^u) (he : 2∣H) (hp : 0<H) (alt : C=1 ∨ C=2^u)
    (cap : C=2^u → 4*a<m*C) : 0<tgtDelta m g C H T a b i j := by
  unfold tgtDelta
  apply Int.natAbs_pos.mpr
  rcases alt with low|high
  · rw [low,mul_one]
    exact tgt_lower fac res gap ml em rows gp tt (by omega) _
  have le := tgt_upper_le (b:=b) (i:=i) em tp gt (show H≤C by omega) (cap high)
  have kp : 0<tgtK m := by unfold tgtK;split <;> omega
  have cp : 0<C := by omega
  exact tgt_upper em tp (by positivity) (by positivity) le

#print axioms tgt_upper_le
#print axioms tgt_seq_le
#print axioms tgt_upper
#print axioms tgt_positive

end FiveSeedForest
