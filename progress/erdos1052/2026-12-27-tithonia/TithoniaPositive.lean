import TithoniaCandidates

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C H T m p q r a b i j E F u g : ℕ}

theorem tth_lower_rows (orr : Odd r) (gap : r=m*p+g) (ml : 4≤m) (em : Even m)
    (go : 0<g) (tt : T=2^((m+g-1)/2)) (hh : H=2^((u+1)/2)) (ou : u%2=1)
    (rows : m≤512 ∨ ¬64∣m) (hp : H≤p) (gp : g≤p)
    (small : 16*q^2<2^u*(p*r))
    (eq : q+E+8*p*b=1+2^u+2*1*T^2+F+8*p*a)
    (sg : (tgtK m:ℤ)*(E-F:ℤ)=2*tgtSign i (tgtK m*H*T)) :
    sldForm m (tgtSign j T) (tgtK m) (tgtK m*H:ℕ) (tgtL m g 1 H T a b i)≠0 := by
  intro zero
  have val := (tgt_abs j T).trans tt
  have jp : (0:ℤ)<tgtK m := by unfold tgtK;split <;> omega
  have high : 2≤H := by rw [hh];exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤(u+1)/2 by omega)
  have hi : (2:ℤ)≤H := by omega
  rw [Nat.cast_mul] at zero
  obtain ⟨k,z,kp,hk,hz,link,dv⟩ := tth_obstruction jp hi (by omega) (by omega) val zero
  obtain ⟨mm,ff,four,md⟩ := tth_multiplier em kp hz dv
  have even := Nat.even_iff.mp (em.mul_right p)
  have parity := Nat.even_iff.mp em
  have odd := Nat.odd_iff.mp orr
  have gm : g+m=2*(m*k)+1 := by omega
  rw [hk] at tt
  have large : 2*(g+1)<T := by
    have := tth_exponential (d:=m*k) (by omega)
    omega
  have zz : z≤ -2 ∨ 2≤z := by
    have : (2:ℤ)≤2^k := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 1≤k by omega)
    omega
  obtain ⟨same,right,rel⟩ := tth_signed gap ml mm ff tt large hh ou hp gp small eq sg zz link
  have ht : (H:ℤ)=2^(m*k) := by exact_mod_cast same.trans tt
  have rd := rel
  rw [ht] at rd
  have div := tth_divisor gm mm rd
  by_cases two : 2≤k
  · exact tth_high (by omega) two rows four gm hz div
  obtain rfl : k=1 := by omega
  have gg : g=m+1 := by omega
  rcases hz with rfl|rfl
  · rw [pow_one,mul_one,←pow_succ',←gg] at div
    exact tth_order (by omega) div
  have gn : (g:ℤ)=4*tgtK m+1 := by omega
  have base : (H:ℤ)^2=2*2^u := by
    rw [hh,Nat.cast_pow,←pow_mul,show (u+1)/2*2=u+1 by omega,pow_succ']
    norm_num
  rw [pow_one,gn] at rel
  exact tth_negative jp hi (by omega : (H:ℤ)≤p) (by omega : (0:ℤ)≤q) base right rel

theorem tth_positive_rows (orr : Odd r) (gap : r=m*p+g) (ml : 4≤m) (em : Even m)
    (go : 0<g) (tt : T=2^((m+g-1)/2)) (tp : 4≤T) (gt : g≤T)
    (hh : H=2^((u+1)/2)) (ou : u%2=1)
    (rows : m≤512 ∨ ¬64∣m) (hp : H≤p) (gp : g≤p)
    (small : 16*q^2<2^u*(p*r)) (alt : C=1 ∨ C=2^u)
    (cap : C=2^u → 4*a<m*C)
    (eq : q+E+8*p*b=1+2^u+2*C*T^2+F+8*p*a)
    (sg : (tgtK m:ℤ)*(E-F:ℤ)=2*tgtSign i (tgtK m*H*T)) :
    0<tgtDelta m g C H T a b i j := by
  unfold tgtDelta
  apply Int.natAbs_pos.mpr
  rcases alt with low|high
  · rw [low,mul_one]
    rw [low] at eq
    exact tth_lower_rows orr gap ml em go tt hh ou rows hp gp small eq sg
  have hc : H≤C := by rw [high,hh];exact Nat.pow_le_pow_right (by decide) (by omega)
  have le := tgt_upper_le (b:=b) (i:=i) em tp gt hc (cap high)
  have kp : 0<tgtK m := by unfold tgtK;split <;> omega
  have cp : 0<C := by rw [high];positivity
  exact tgt_upper em tp (by positivity) (by positivity) le

#print axioms tth_lower_rows
#print axioms tth_positive_rows

end FiveSeedForest
