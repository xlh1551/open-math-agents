import MeadowsweetResidues

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem narcissus_even (low : 2≤y) : primorial y%4=2 := by
  have ev := Nat.prime_two.dvd_primorial_iff.mpr low
  by_contra bad
  have div : 2*2∣primorial y := by omega
  exact Nat.prime_two.not_isUnit (squarefree_primorial y _ div)

theorem narcissus_choose (odd : t%2=1) (small : t<16) :
    ∃ r : ℕ, r<8 ∧ (9+2*r*(2*r+1))%16=t := by
  have tab : ∀ i : Fin 16, i.val%2=1 →
      ∃ r : Fin 8, (9+2*r.val*(2*r.val+1))%16=i.val := by decide +kernel
  obtain ⟨r,hit⟩ := tab ⟨t,small⟩ odd
  exact ⟨r.val,r.isLt,hit⟩

theorem narcissus_square (odd : M%2=1) : M*M%8=1 := by
  have tab : ∀ i : Fin 8, i.val%2=1 → i.val*i.val%8=1 := by decide +kernel
  rw [Nat.mul_mod]
  exact tab ⟨M%8, Nat.mod_lt _ (by decide)⟩ (by change M%8%2=1;omega)

theorem narcissus_offset (large : 3≤N) (r : ℕ) :
    ∃ u : ℕ, 8*N≤u ∧ primorial N∣u ∧ u ≡ 2*r [MOD 16] := by
  obtain ⟨M,eq⟩ := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2≤N)
  have even := narcissus_even (by omega : 2≤N)
  have sq := narcissus_square (by omega : M%2=1)
  have size := le_primorial_self (n:=N)
  refine ⟨(8+r*M)*primorial N,?_,dvd_mul_left _ _,?_⟩
  · exact Nat.mul_le_mul (by omega) size
  have md : 2*(M*M) ≡ 2 [MOD 16] := by unfold Nat.ModEq;omega
  have start : 16*M ≡ 0 [MOD 16] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [eq,show (8+r*M)*(2*M)=16*M+2*(M*M)*r by ring]
  simpa only [zero_add] using start.add (md.mul_right r)

#print axioms narcissus_even
#print axioms narcissus_choose
#print axioms narcissus_square
#print axioms narcissus_offset

end FiveSeedForest
