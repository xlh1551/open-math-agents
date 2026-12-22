import EdelCard

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_band_mem (lo : 100*M<e) (hi : e≤200*M) (df : d*f=2^e+1)
    (split : e=a+c) (lt : a<c) (big : 1<f) (legal : EdelPath f)
    (eq : 2^(c-a)*elmDistance f (2^a)^2+1=f*q) (low : 2*q≤2^(c-a))
    (gap : c-a<M) (cap : q<2^t) : e∈laurelBand M (edelSet t) := by
  let k := min (c-a) t
  have odd : Odd f := Nat.odd_iff.mpr
    ((rose_parity ((mul_comm _ _).trans df) (by omega)).resolve_right (by omega)).1
  have small : q<2^k := by
    have pos : 0<2^(c-a) := by positivity
    unfold k
    rcases le_total (c-a) t with l|r
    · rw [min_eq_left l];omega
    rw [min_eq_right r]
    exact cap
  have mod : f*q ≡ 1 [MOD 2^k] := by
    rw [←eq]
    have z : 2^(c-a)*elmDistance f (2^a)^2 ≡ 0 [MOD 2^k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _)
    simpa using z.add_right 1
  obtain ⟨w,ex,_,eqw⟩ := yew_identity df split lt
  have wq : w=q := Nat.eq_of_mul_eq_mul_left (by omega : 0<f) (eqw.symm.trans eq)
  subst w
  exact magnolia_wide_mem lo hi df split lt ex eq gap
    (edel_set_mem (min_le_right _ _) legal big odd small mod)

theorem edel_large (lo : 100*M<e) (hi : e≤200*M) (away : e∉edelBand M t)
    (room : 2*t≤M) (odd : Odd e) (df : d*f=2^e+1) (split : e=a+c)
    (lt : a<c) (big : 1<f) (below : f<2^a) (legal : EdelPath f)
    (eq : 2^(c-a)*elmDistance f (2^a)^2+1=f*q) (low : 2*q≤2^(c-a)) :
    2^t≤q := by
  by_contra! cap
  rcases acacia_pair big df split lt eq with reg|pair
  · have cmp := reg.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left cap (by decide : (2:ℕ)≠0)) (by decide))
    rw [←pow_mul,←pow_succ'] at cmp
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp
    have parity := Nat.odd_iff.mp odd
    exact away (mem_union_left _ (edel_band_mem lo hi df split lt big legal eq low (by omega) cap))
  obtain ⟨v,_,he,⟨rfl,rfl⟩|⟨rfl,_⟩⟩ := pair.2 <;> omega

theorem edel_gap (H : PeonyLower e d a h u q) (lo : 100*M<e) (hi : e≤200*M)
    (away : e∉edelBand M t) (room : 2*t≤M) (odd : Odd e) (legal : EdelPath d)
    (low : 2*q≤2^u) (cap : q*2^(2*h)<2^(a+u+3))
    (up : 0<u) (fail : e+15<4*h+Nat.log 2 e) :
    2^t≤q ∧ 4*h+2*t≤e+u+4 ∧ 2*t+4≤u+Nat.log 2 M := by
  obtain ⟨f,df⟩ := H.dvd
  have split := H.split
  have c : e=a+(a+u) := by omega
  have lim : 2^t≤q := by
    apply edel_large lo hi away room odd ((mul_comm f d).trans df.symm) c
      (by omega) H.big H.below legal
    · rw [Nat.add_sub_cancel_left,show elmDistance d (2^a)=2^a-d by
        have := H.below;unfold elmDistance;omega]
      exact H.first
    rwa [Nat.add_sub_cancel_left]
  have bound := (Nat.mul_le_mul_right (2^(2*h)) lim).trans_lt cap
  rw [←pow_add] at bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  have := violet_log (by omega) hi
  exact ⟨lim,by omega,by omega⟩

#print axioms edel_band_mem
#print axioms edel_large
#print axioms edel_gap

end FiveSeedForest
