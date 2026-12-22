import NerinePartner

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_distance (H : KalmiaSide e d j h u q C)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (large : 361≤e) (dv : 120*e∣d-1)
    (legal : Ivy (d-1)) (oh : h%2=1) (ou : u%2=1)
    (room : u+3≤j) (sc : 2*k+4*h=e+u)
    (lo : 2^k<q) (hi : q≤2^(k+2)) :
    (30*p≤q ∨ 30*p≤2^u) ∧ (e<2*j → 40*p≤q ∨ 40*p≤2^u) := by
  obtain ⟨md,eight⟩ := nerine_partner H pp op fac large dv
  rcases H with ⟨rfl,H⟩|⟨rfl,f,x,ux,H⟩
  · have := H.split
    exact ⟨nerine_lower op ou md eight,by omega⟩
  have ee : e%8=1 := by rw [fac];exact nerine_eight op
  have ne := nerine_upper H legal ee oh ux ou room sc lo hi
  obtain ⟨small,_,same,_⟩ := nerine_shape (q:=q) ou ((u+1)/2) (by omega)
  have both : 2^((u+3)/2)+q ≡ 1+2^u+2*2^u [MOD 8] := by
    rw [add_comm _ q];exact eight.add same
  have hit := nerine_far (b:=3) op md both ne
  have pos : 0<2^((u+3)/2) := by positivity
  omega

theorem nerine_growth (large : 361≤e) :
    8≤Nat.log 2 e ∧ 32*(Nat.log 2 e+3)≤e := by
  have a : 2^8<2^(Nat.log 2 e+1) := (show 2^8≤e by omega).trans_lt (Nat.lt_pow_succ_log_self (by decide) e)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
  refine ⟨by omega,?_⟩
  by_cases high : 16≤Nat.log 2 e
  · exact (lantana_growth _ high).trans (Nat.pow_log_le_self 2 (by omega))
  have p := Nat.pow_log_le_self 2 (show e≠0 by omega)
  rcases lt_or_ge (Nat.log 2 e) 10 with lo|hi
  · by_cases nine : 9≤Nat.log 2 e
    · have h := (Nat.pow_le_pow_right (by decide : 0<2) nine).trans p
      omega
    omega
  have h := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans p
  omega

#print axioms nerine_distance
#print axioms nerine_growth

end FiveSeedForest
