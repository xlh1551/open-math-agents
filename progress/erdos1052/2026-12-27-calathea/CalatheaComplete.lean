import CalatheaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem clt_complete (D : Data n S) (large : 17≤padicValNat 2 n)
    (start : 2^16≤oddCost S (sourceForest n S 2)) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      ∃ m : ℕ,1≤m ∧ e≤p^m ∧ m^(Nat.log2 K)≤2^(25*K) ∧
        (2^128≤K → m^(Nat.log2 K)≤2^(10*K)) := by
  intro e K
  obtain ⟨p,le,pp,pb,pr,ps,comp,m,mp,size,bound⟩ := clt_param D large (cltScale K)
  obtain ⟨_,budget,width,high⟩ := clt_budget (K:=K) start
  refine ⟨p,le,pp,pb,pr,ps,comp,m,mp,size,clt_rate mp bound width (by omega),?_⟩
  intro huge
  exact clt_rate mp bound (high huge) (by omega)

theorem clt_exponent {K m L : ℕ} (kp : 0<Nat.log2 K)
    (lim : m^(Nat.log2 K)≤2^L) : m≤2^(L/Nat.log2 K+1) := by
  apply (Nat.pow_le_pow_iff_left kp.ne').mp
  rw [←pow_mul]
  have split := Nat.div_add_mod L (Nat.log2 K)
  have small := Nat.mod_lt L kp
  apply lim.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul,one_mul,mul_comm (L/Nat.log2 K)]
  omega

theorem clt_explicit (D : Data n S) (large : 17≤padicValNat 2 n)
    (start : 2^16≤oddCost S (sourceForest n S 2)) :
    let e := padicValNat 2 n
    let K := oddCost S (sourceForest n S 2)
    ∃ p : ℕ,p≤e ∧ p.Prime ∧ 31≤p ∧ p%6=1 ∧ ArnSeed n S p ∧ ¬(arnU p).Prime ∧
      e≤p^(2^(25*K/Nat.log2 K+1)) ∧
      (2^128≤K → e≤p^(2^(10*K/Nat.log2 K+1))) := by
  intro e K
  obtain ⟨p,le,pp,pb,pr,ps,comp,m,_,size,r1,r2⟩ := clt_complete D large start
  have low : 16≤Nat.log2 K := (Nat.le_log2 (by unfold K;omega : K≠0)).mpr start
  have pos : 0<Nat.log2 K := by omega
  exact ⟨p,le,pp,pb,pr,ps,comp,
    size.trans (Nat.pow_le_pow_right pp.pos (clt_exponent pos r1)),
    fun h => size.trans (Nat.pow_le_pow_right pp.pos (clt_exponent pos (r2 h)))⟩

#print axioms clt_complete
#print axioms clt_exponent
#print axioms clt_explicit

end FiveSeedForest
