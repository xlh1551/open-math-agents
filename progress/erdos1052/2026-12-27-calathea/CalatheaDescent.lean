import CalatheaChain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t : ℕ} {S : Finset ℕ}

theorem clt_descent (D : Data n S) (seed : ArnSeed n S t) (tp : t.Prime)
    (big : 13≤t) (res : t%6=1) (d : ℕ) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      cltCost d n S p≤cltCost d n S t ∧
      ∃ x : ℕ,1≤x ∧ t≤p^x ∧ x^d≤2^(cltCost d n S t-cltCost d n S p) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases prime : (arnU t).Prime
    · obtain ⟨f,a,k,split,af,ap,ab,ra,next,kp,lift,paid⟩ := clt_branch D seed big res prime d
      obtain ⟨p,le,pp,pb,pr,ps,comp,floor,x,xp,size,bound⟩ := ih a (by omega) next ap ab ra
      refine ⟨p,by omega,pp,pb,pr,ps,comp,by omega,x*k+1,by omega,?_,?_⟩
      · calc
          t ≤ f*31 := by omega
          _ ≤ (p^x)^k*p := Nat.mul_le_mul (lift.trans (Nat.pow_le_pow_left size _)) pb
          _ = p^(x*k+1) := by rw [←pow_mul,pow_succ]
      let m := cltCost d n S a-cltCost d n S p
      have room : m+d*k≤cltCost d n S t-cltCost d n S p := by unfold m;omega
      have growth : (k+1)^d≤2^(d*k) := by
        simpa only [Nat.add_sub_cancel] using clt_outer d (k+1) (by omega)
      calc
        (x*k+1)^d ≤ (x*(k+1))^d := Nat.pow_le_pow_left (by rw [mul_add,mul_one];omega) _
        _ = x^d*(k+1)^d := mul_pow _ _ _
        _ ≤ 2^m*2^(d*k) := Nat.mul_le_mul bound growth
        _ = 2^(m+d*k) := (pow_add 2 m (d*k)).symm
        _ ≤ 2^(cltCost d n S t-cltCost d n S p) := Nat.pow_le_pow_right (by decide) room
    have localTest := asc_link D tp big res seed prime
    exact ⟨t,le_rfl,tp,ast_index localTest,res,seed,prime,le_rfl,
      1,le_rfl,by rw [pow_one],by simp⟩

#print axioms clt_descent

end FiveSeedForest
