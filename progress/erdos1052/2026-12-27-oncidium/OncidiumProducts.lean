import OncidiumPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem onc_near_log (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : p<r) (gap : 2*(r-p)≤a)
    (win : elmDistance e (2*bayWidth d)+(r-p)≤a ∨
      (2*bayWidth d≤e ∧ elmDistance e (2*bayWidth d)+3*(r-p)≤2*a)) :
    Nat.log 2 e≤2*a := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have lt : p<2^a := by
    by_contra! big
    have logp := Nat.le_log_of_pow_le (by decide : 1<2) big
    have sq : 2^(2*a)≤p^2 := by
      rw [mul_comm 2 a,pow_mul]
      exact Nat.pow_le_pow_left big 2
    have logs := Nat.le_log_of_pow_le (by decide : 1<2) sq
    apply fail.not_ge
    apply oncPrior_myrtle_log D free pp rp fac near
    · omega
    rcases win with left|⟨side,right⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨side,by omega⟩
  have rt : r<2^(a+1) := by
    have := Nat.lt_two_pow_self (n:=a)
    rw [pow_succ]
    omega
  rw [fac]
  have hi := Nat.mul_lt_mul_of_lt_of_lt lt rt
  rw [←pow_add,show a+(a+1)=2*a+1 by omega] at hi
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos pp.pos rp.pos).ne' hi)

theorem onc_product_log (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : p<r) (gap : r-p≤U)
    (win : elmDistance e (2*bayWidth d)≤U) : Nat.log 2 e≤4*U := by
  have := onc_near_log (a:=2*U) bad pp rp fac near (by omega) (Or.inl (by omega))
  omega

theorem onc_lower_log (bad : PoppyBad e d) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (near : p<r) (gap : 3*(r-p)≤U)
    (side : 2*bayWidth d≤e) (win : elmDistance e (2*bayWidth d)≤U) :
    Nat.log 2 e≤2*U :=
  onc_near_log (a:=U) bad pp rp fac near (by omega) (Or.inr ⟨side,by omega⟩)

theorem onc_bounded (N U : ℕ) (pos : 0<N) :
    ∃ F : Finset ℕ, F.card^36≤2^(1056+5*U)*N^5 ∧
      ∀ e, e∈F ↔ e≤N ∧ ∃ d, PoppyBad e d ∧ elmDistance e (2*bayWidth d)≤U := by
  refine ⟨(oncSet (Nat.log 2 N) U).filter (·≤N),
    (Nat.pow_le_pow_left (card_filter_le _ _) _).trans (onc_power pos U),?_⟩
  intro e
  rw [mem_filter,onc_mem]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Nat.log_mono_right h.1,h.2⟩,h.1⟩⟩

#print axioms onc_near_log
#print axioms onc_product_log
#print axioms onc_lower_log
#print axioms onc_bounded

end FiveSeedForest
