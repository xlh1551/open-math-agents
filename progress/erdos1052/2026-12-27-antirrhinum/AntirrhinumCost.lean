import AnthyllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem atr_term {p t x : ℕ} (big : 8192≤p) (tp : 2≤t)
    (xx : x=2^(2*t)) (lo : x<p) (hi : p≤4*x) :
    atyRate p*((Nat.log 2 p:ℚ)+1) ≤ 16*(t:ℚ)/x := by
  have lg : Nat.log 2 p ≤ 2*t+2 := by
    have high : p≤2^(2*t+2) := by rw [pow_add,←xx,mul_comm];exact hi
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ((Nat.pow_log_le_self 2 (by omega : p≠0)).trans high)
  have xn : (0:ℚ)<x := by rw [xx];positivity
  have px : (x:ℚ)≤p := by exact_mod_cast lo.le
  have rate : atyRate p≤(4:ℚ)/x := (aty_rate big).2.trans (div_le_div₀ (by norm_num) (by norm_num) xn px)
  have bd : ((Nat.log 2 p:ℚ)+1)≤4*t := by
    exact_mod_cast (show Nat.log 2 p+1≤4*t by omega)
  calc
    _ ≤ ((4:ℚ)/x)*(4*t) :=
      mul_le_mul rate bd (by positivity) (by positivity)
    _ = _ := by ring

theorem atr_shell {t : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S, Nat.Prime p ∧ 8192≤p ∧ 2^(2*t)<p ∧ p≤2^(2*(t+1))) :
    (∑ p∈S,atyRate p*((Nat.log 2 p:ℚ)+1)) ≤ 64 := by
  rcases S.eq_empty_or_nonempty with eq|nonempty
  · rw [eq,sum_empty];norm_num
  obtain ⟨q,hq⟩ := nonempty
  have tp : 2≤t := by
    have h : 2^13≤(2:ℕ)^(2*(t+1)) := (pr q hq).2.1.trans (pr q hq).2.2.2
    have := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp h
    omega
  let x : ℕ := 2^(2*t)
  have eq : 2^(2*(t+1))=4*x := by rw [mul_add,pow_add,mul_comm ((2:ℕ)^(2*t))];rfl
  have sub : S ⊆ (Ioc x (4*x)).filter Nat.Prime := by
    intro p hp
    obtain ⟨prime,_,lo,hi⟩ := pr p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans_eq eq⟩,prime⟩
  have count : t*S.card ≤ 4*x := (Nat.mul_le_mul_left _ (card_le_card sub)).trans
    (agr_upper 4 x t rfl)
  have c : (t:ℚ)*S.card ≤ 4*x := by exact_mod_cast count
  have xn : (0:ℚ)<x := by unfold x;positivity
  calc
    _ ≤ ∑ _p∈S,16*(t:ℚ)/x := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_,big,lo,hi⟩ := pr p hp
      exact atr_term big tp rfl lo (hi.trans_eq eq)
    _ ≤ 64 := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc]
      apply (div_le_iff₀ xn).mpr
      linarith only [c]

theorem atr_cost {r : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S, Nat.Prime p ∧ 8192≤p ∧ p≤2^(2*r)) :
    (∑ p∈S, atyRate p * ((Nat.log 2 p:ℚ)+1)) ≤ 64*(r:ℚ) := by
  induction r generalizing S with
  | zero =>
    have empty : S=∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨_,l,h⟩ := pr p hp
      norm_num at h
      omega
    simp [empty]
  | succ t ih =>
    let test := fun p : ℕ => p≤2^(2*t)
    have lo := ih (S.filter test) (by
      intro p hp
      obtain ⟨h,k⟩ := mem_filter.mp hp
      exact ⟨(pr p h).1,(pr p h).2.1,k⟩)
    have hi := atr_shell (t:=t) (S.filter fun p => ¬test p) (by
      intro p hp
      obtain ⟨h,k⟩ := mem_filter.mp hp
      exact ⟨(pr p h).1,(pr p h).2.1,lt_of_not_ge k,(pr p h).2.2⟩)
    rw [←sum_filter_add_sum_filter_not _ test,Nat.cast_succ]
    linarith only [lo,hi]

#print axioms atr_term
#print axioms atr_shell
#print axioms atr_cost

end FiveSeedForest
