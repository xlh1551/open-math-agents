import QuinoaWindows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem quinoa_k (W : XenonWitness e d j h u q k) (ep : e.Prime) (res : e%6=1) :
    6≤k := by
  have ou : u%2=1 := by have := W.lower.split;omega
  have five : e%5≠0 := by
    intro bad
    have := (Nat.dvd_prime ep).mp (Nat.dvd_of_mod_eq_zero bad : 5∣e)
    omega
  obtain ⟨one,three,five',seven⟩ := xenon_table res five ou
  have z := W.exactK
  rcases (show e%8=1 ∨ e%8=3 ∨ e%8=5 ∨ e%8=7 by omega) with r|r|r|r
  · have := one r;omega
  · have := three r;omega
  · have := five' r;omega
  have := seven r;omega

theorem quinoa_signed (eq : XenonEq e u q k) (wu : w≤u) (wv : w≤(u+3)/2) :
    q+e%2^w*k ≡ 3 [MOD 2^w] := by
  have b : 2^u ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 wu)
  have v : 2^((u+3)/2) ≡ 0 [MOD 2^w] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 wv)
  apply (((Nat.mod_modEq e (2^w)).mul_right k).add_left q).trans
  rcases eq with ⟨_,eq⟩|⟨_,eq⟩
  · have aux := v.add_right (q+e*k)
    rw [zero_add,←add_assoc,eq] at aux
    exact aux.symm.trans (by simpa only [add_zero] using b.add_left 3)
  rw [eq]
  simpa only [add_zero] using (b.add_left 3).add v

theorem quinoa_negative (inv : q*d ≡ 1 [MOD 2^w]) (md : q+c*k ≡ 3 [MOD 2^w])
    (large : 3≤c*k) : 2^w∣(c*k-3)*d+1 := by
  have zero : q+(c*k-3) ≡ 0 [MOD 2^w] := by
    apply Nat.ModEq.add_right_cancel' 3
    rw [add_assoc,Nat.sub_add_cancel large,zero_add]
    exact md
  have aux := zero.mul_right d
  rw [add_mul,zero_mul,add_comm] at aux
  exact Nat.modEq_zero_iff_dvd.mp ((inv.symm.add_left _).trans aux)

#print axioms quinoa_k
#print axioms quinoa_signed
#print axioms quinoa_negative

end FiveSeedForest
