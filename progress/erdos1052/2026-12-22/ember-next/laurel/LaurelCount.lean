import LaurelAny
import SorrelWords

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem laurel_words (M : ℕ) : 4*(sorrelQ M).card≤ ivySize M := by
  have le : (sorrelQ M).card≤(ivyWords (ivyWidth M)).card := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=ivyWords (ivyWidth M)) (fun w _ => sorrel_fiber M w)).trans
    rw [sum_const,smul_eq_mul,mul_one]
  exact (Nat.mul_le_mul_left _ le).trans (ivy_size M)

theorem laurel_count (size : 7≤M) : (laurelBand M (sorrelQ M)).card^32≤2^253*M^15 := by
  have small : ∀q∈sorrelQ M,q≤M := by
    intro q hit
    obtain ⟨w,_,hq⟩ := mem_biUnion.mp hit
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
  have bound := (laurel_card (by omega) _ small).trans (laurel_words M)
  exact (Nat.pow_le_pow_left bound 32).trans (ivy_scale (by omega))

theorem laurel_divisor (size : 7≤M) (A : IvyInput e) (lo : 100*M<e) (hi : e≤200*M)
    (good : e∉laurelBand M (sorrelQ M)) (scale : 2*L+2≤M)
    (big : 1<d) (dv : d∣2^e+1) (proper : d<2^e+1) (upper : e<2*c) :
    L*2^c<elmDistance d (2^c)^2 := by
  by_contra! fail
  obtain ⟨f,a,q,other,df,split,lt,ex,two,fit⟩ :=
    laurel_witness lo scale big dv proper upper fail
  obtain ⟨r,nine,_,second,side⟩ := A d f a c big other df split lt
  have same := Nat.eq_of_mul_eq_mul_left (by omega : 0<f) (second.symm.trans two)
  subst r
  obtain ⟨lim,_,law⟩ := side (by omega)
  have legal := law (by omega)
  have hit := sorrel_word nine two legal (by omega : q≤M) (by omega)
  have bound := acacia_bound (by omega) (by omega) two
  exact good (laurel_mem size lo hi df split lt ex two (by omega) (by omega) hit)

theorem laurel_exceptions (size : 7≤M) :
    ∃E : Finset ℕ,E.card^32≤2^253*M^15 ∧ (∀e∈E,100*M<e ∧ e≤200*M) ∧
      ∀e : ℕ,IvyInput e → 100*M<e → e≤200*M → e∉E →
      ∀L d c : ℕ,2*L+2≤M → 1<d → d∣2^e+1 → d<2^e+1 → e<2*c →
      L*2^c<elmDistance d (2^c)^2 :=
  ⟨laurelBand M (sorrelQ M),laurel_count size,fun _ h => laurel_interval _ _ h,
    fun _ A lo hi good _ _ _ => laurel_divisor size A lo hi good⟩

theorem laurel_ratio (power : N^32≤2^253*M^15) (large : 2^253*H^32<M^17) :
    H*N<M := by
  apply (Nat.pow_lt_pow_iff_left (by decide : (32:ℕ)≠0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ power).trans_lt
  rw [←mul_assoc,mul_comm (H^32),show M^32=M^17*M^15 by rw [←pow_add]]
  have pos : 0<M := by by_contra! h;rw [show M=0 by omega] at large;norm_num at large
  exact Nat.mul_lt_mul_of_pos_right large (by positivity)

#print axioms laurel_words
#print axioms laurel_count
#print axioms laurel_divisor
#print axioms laurel_exceptions
#print axioms laurel_ratio

end FiveSeedForest
