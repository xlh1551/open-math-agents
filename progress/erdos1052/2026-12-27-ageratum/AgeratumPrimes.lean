import AdonisHeight
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P T X a b c d h i j k m n p q r s t u v w x y z : ℕ}

-- The binomial-coefficient estimate follows AniseChoose and AnisePrimes.
def agrPi (N : ℕ) : ℕ := Nat.count Nat.Prime (N+1)

theorem agr_pi_pos (hi : 2≤N) : 0<agrPi N := by
  unfold agrPi
  rw [Nat.count_eq_card_filter_range]
  exact card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩

theorem agr_choose (pos : 0<N) (hk : k≤N) :
    N.choose k ≤ N^agrPi N := by
  let P := (range (N+1)).filter Nat.Prime
  have eq : (∏ p∈P,p^(N.choose k).factorization p) = N.choose k := by
    refine Eq.trans (prod_filter_of_ne ?_) (Nat.prod_pow_factorization_choose N k hk)
    intro p _ h
    by_contra np
    exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ np,pow_zero])
  have card : agrPi N=P.card := Nat.count_eq_card_filter_range _ _
  calc
    _ = ∏ p∈P,p^(N.choose k).factorization p := eq.symm
    _ ≤ ∏ _p∈P,N := prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le pos
    _ = _ := by rw [prod_const,card]

theorem agr_binomial (pos : 0<N) : 2^N ≤ (N+1)*N^agrPi N := by
  rw [←Nat.sum_range_choose]
  calc
    _ ≤ ∑ _k∈range (N+1),N^agrPi N :=
      sum_le_sum fun _ hk => agr_choose pos (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem agr_pi_raw (pos : 0<N) (up : N<2^(t+1)) :
    N≤(t+1)*(agrPi N+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_mul,pow_succ']
  exact (agr_binomial pos).trans
    (Nat.mul_le_mul up (Nat.pow_le_pow_left up.le _))


theorem agr_upper (C x t : ℕ) (xx : x=2^(2*t)) :
    t*((Ioc x (C*x)).filter Nat.Prime).card≤C*x := by
  let S := (Ioc x (C*x)).filter Nat.Prime
  have sub : S ⊆ (range (C*x+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp h).2),pr⟩
  have hpow : 2^(2*t*S.card)≤2^(2*(C*x)) := by
    calc
      _ = ∏ _p∈S,x := by rw [prod_const,xx,pow_mul]
      _ ≤ ∏ p∈S,p := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun _ hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      _ ≤ primorial (C*x) := prod_le_prod_of_subset_of_one_le' sub
        (fun p hp _ => (mem_filter.mp hp).2.pos)
      _ ≤ 4^(C*x) := primorial_le_four_pow _
      _ = _ := by rw [pow_mul 2 2 (C*x)]; norm_num
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  rw [mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

theorem agr_large_power (ht : 16≤t) : 36*t≤2^(2*t) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [mul_add 2 t 1,pow_add]
    omega

theorem agr_lower (ht : 16≤t) (xx : x=2^(2*t)) :
    ∃ T : Finset ℕ, x/t≤T.card ∧ ∀p∈T,p.Prime ∧ x<p ∧ p≤x^2 := by
  have large : 36*t≤x := xx.symm ▸ agr_large_power ht
  have pos : 0<x := by omega
  have exp : x^2=2^(4*t) := by rw [xx,←pow_mul];congr 1;omega
  have top : x^2<2^(4*t+1) := by rw [pow_succ 2 (4*t),←exp]; nlinarith
  have lower := agr_pi_raw (by positivity : 0<x^2) top
  have plenty : 3*x≤agrPi (x^2) := by
    by_contra! small
    have bad := (Nat.pow_two x).symm.le.trans lower
    have cmp := Nat.mul_le_mul_left (4*t+1) (show agrPi (x^2)+1≤3*x by omega)
    have fail : (4*t+1)*(3*x)<x*x := by
      rw [←mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pos
    exact (not_lt_of_ge (bad.trans cmp)) fail
  let S := (range (x^2+1)).filter Nat.Prime
  have card : agrPi (x^2)=S.card := Nat.count_eq_card_filter_range _ _
  refine ⟨S.filter (fun p => x<p),?_,?_⟩
  · have eq := card_filter_add_card_filter_not (s:=S) (fun p => x<p)
    have le : (S.filter (fun p => ¬x<p)).card≤x+1 := by
      rw [←card_range (x+1)]
      exact card_le_card fun p hp => mem_range.mpr
        (by have := (mem_filter.mp hp).2; omega)
    have := Nat.div_le_self x t
    omega
  intro p hp
  obtain ⟨h,lt⟩ := mem_filter.mp hp
  obtain ⟨h,pr⟩ := mem_filter.mp h
  exact ⟨pr,lt,Nat.le_of_lt_succ (mem_range.mp h)⟩

#print axioms agr_pi_pos
#print axioms agr_choose
#print axioms agr_binomial
#print axioms agr_pi_raw
#print axioms agr_upper
#print axioms agr_large_power
#print axioms agr_lower

end FiveSeedForest
