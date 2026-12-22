import TansyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tansy_min_upper (bad : PoppyBad e d) (hi : e<2*bayWidth d) :
    e≤(4*Nat.log 2 e-6)*tansyLift e.minFac := by
  have large := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have low := (sedge_index bad hp.one_lt (Nat.minFac_dvd e)).1
  have gap := (poppy_width bad).1
  have log : 16≤Nat.log 2 e :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr large
  have np : ¬e.Prime := by
    intro ep
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    exact fail.not_ge (jade_range D free ep (Or.inl (by omega)))
  have le := Nat.minFac_sq_le_self (show 0<e by omega) np
  have up := (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp.ne_zero) 2).trans le
  rw [←pow_mul] at up
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : e≠0)).mpr up
  obtain ⟨n,S,D,free,rfl,_⟩ := bad
  obtain ⟨F,m,_,val,_,mm,least,prime,wd,ht,_⟩ := camellia_decode D free
  rw [wd] at hi
  rw [ht] at gap
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have dvd : F.value∣2^padicValNat 2 n+1 := by rw [val];exact free.2.1
  have step := tansy_upper (w:=Nat.log 2 (padicValNat 2 n)-4) F mm least prime odd dvd
    (by omega) (Nat.minFac_dvd (padicValNat 2 n)) hi (by omega) (by omega)
  rwa [show 4*Nat.log 2 (padicValNat 2 n)-6=10+4*(Nat.log 2 (padicValNat 2 n)-4) by omega]

#print axioms tansy_min_upper

end FiveSeedForest
