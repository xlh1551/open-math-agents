import IndigoWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_sub (eq : q ≡ 3+z [MOD M]) (bound : z<M) (lo : 3≤M) :
    (q%M+M-3)%M=z := by
  have hit : q%M+M-3 ≡ z [MOD M] := by
    apply Nat.ModEq.add_right_cancel' 3
    rw [Nat.sub_add_cancel (by omega),add_comm z]
    unfold Nat.ModEq
    rw [Nat.add_mod_right,Nat.mod_mod]
    exact eq
  exact Eq.trans hit (Nat.mod_eq_of_lt bound)

theorem indigo_test {W : ℕ} (H : GingerRecord e d j h u g m q k)
    (lo : 3≤w) (mid : w≤W) (enough : W≤r) (endp : r≤u)
    (bound : z<2^w) (par : z%4=2) (eq : q ≡ 3+z [MOD 2^r])
    (table : indigoCheck w W C=true) : IndigoCRT z C := by
  have legal := wattle_ivy H.witness.path
  have dp := H.witness.lower.big
  have eight := (jade_small_mod H.witness.dv (by omega)).2.2
  obtain ⟨v,legal',form⟩ := yucca_strip legal eight
  have room : 2^w∣8*2^(w-3) := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(w-3)=w by omega]
  obtain ⟨a,same,ok⟩ := indigo_word table room legal' form
  simp only [indigoTrial,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq] at ok
  have inv := iris_inverse H.witness.lower
  rw [mul_comm] at inv
  have iq : d*(q%2^w) ≡ 1 [MOD 2^w] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod_mod]
    exact inv.of_dvd (pow_dvd_pow 2 (by omega))
  have t := yucca_inverse lo (Nat.odd_iff.mpr (by omega)) (Nat.mod_lt _ (by positivity)) same iq ok.1
  have sub := indigo_sub (eq.of_dvd (pow_dvd_pow 2 (show w≤r by omega))) bound
    ((show 3≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) lo))
  have check := ok.2
  rw [t,sub] at check
  rcases check with ⟨⟨mul,odd⟩,no⟩|done
  · have v := eq.of_dvd (pow_dvd_pow 2 enough)
    exact False.elim (hyssop_impossible legal (by omega) (by omega : 3≤W)
      ((v.symm.mul_left d).trans (inv.of_dvd (pow_dvd_pow 2 (by omega))))
      (Nat.odd_iff.mpr (by omega)) mul odd no)
  exact done

#print axioms indigo_sub
#print axioms indigo_test

end FiveSeedForest
