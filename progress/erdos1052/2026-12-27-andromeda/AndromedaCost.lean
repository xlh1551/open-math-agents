import AnagallisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

noncomputable def angRate (p : ℕ) : ℚ := ((angRoots p).card:ℚ)/p

theorem andm_rate (p : ℕ) : 0≤angRate p := by
  unfold angRate
  positivity

theorem andm_term {p t x : ℕ} (pp : p.Prime) (tp : 2≤t)
    (xx : x=2^(2*t)) (lo : x<p) (hi : p≤4*x) :
    angRate p*((Nat.log 2 p:ℚ)+1) ≤ 8*(t:ℚ)/x := by
  have lg : Nat.log 2 p ≤ 2*t+2 := by
    have high : p≤2^(2*t+2) := by rw [pow_add,←xx,mul_comm];exact hi
    exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ((Nat.pow_log_le_self 2 pp.ne_zero).trans high)
  have xn : (0:ℚ)<x := by rw [xx];positivity
  have px : (x:ℚ)≤p := by exact_mod_cast lo.le
  have n : ((angRoots p).card:ℚ)≤2 := by exact_mod_cast ang_two pp
  have bd : ((Nat.log 2 p:ℚ)+1)≤4*t := by
    exact_mod_cast (show Nat.log 2 p+1≤4*t by omega)
  calc
    _ ≤ ((2:ℚ)/x)*(4*t) :=
      mul_le_mul (div_le_div₀ (by norm_num) n xn px) bd (by positivity) (by positivity)
    _ = _ := by ring

theorem andm_shell {t : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S, Nat.Prime p ∧ 256≤p ∧ 2^(2*t)<p ∧ p≤2^(2*(t+1))) :
    (∑ p∈S,angRate p*((Nat.log 2 p:ℚ)+1)) ≤ 32 := by
  rcases S.eq_empty_or_nonempty with eq|nonempty
  · rw [eq,sum_empty];norm_num
  obtain ⟨q,hq⟩ := nonempty
  have tp : 2≤t := by
    have h : 2^8≤(2:ℕ)^(2*(t+1)) := (pr q hq).2.1.trans (pr q hq).2.2.2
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
    _ ≤ ∑ _p∈S,8*(t:ℚ)/x := by
      apply sum_le_sum
      intro p hp
      obtain ⟨prime,_,lo,hi⟩ := pr p hp
      exact andm_term prime tp rfl lo (hi.trans_eq eq)
    _ ≤ 32 := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc]
      apply (div_le_iff₀ xn).mpr
      linarith only [c]

theorem andm_cost {r : ℕ} (S : Finset ℕ)
    (pr : ∀ p∈S, Nat.Prime p ∧ 256≤p ∧ p≤2^(2*r)) :
    (∑ p∈S, angRate p * ((Nat.log 2 p:ℚ)+1)) ≤ 32*(r:ℚ) := by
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
    have hi := andm_shell (t:=t) (S.filter fun p => ¬test p) (by
      intro p hp
      obtain ⟨h,k⟩ := mem_filter.mp hp
      exact ⟨(pr p h).1,(pr p h).2.1,lt_of_not_ge k,(pr p h).2.2⟩)
    rw [←sum_filter_add_sum_filter_not _ test,Nat.cast_succ]
    linarith only [lo,hi]

#print axioms andm_rate
#print axioms andm_term
#print axioms andm_shell
#print axioms andm_cost

end FiveSeedForest
