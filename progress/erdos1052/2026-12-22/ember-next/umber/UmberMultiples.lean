import UmberDivisors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umber_multiples (N b : ℕ) :
    (∑ z∈umberSet N b,N/z)=∑ i∈range N,(umberDiv (i+1) b).card := by
  simp_rw [←Nat.card_multiples]
  conv_lhs => arg 2;ext z;rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have il := mem_range.mp hi
  rw [←card_filter]
  have eq : (umberSet N b).filter (fun z => z∣i+1)=umberDiv (i+1) b := by
    ext z
    rw [mem_filter,umber_mem,umber_div (Nat.succ_pos _)]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(Nat.le_of_dvd (Nat.succ_pos _) h.2).trans il,h.1⟩,h.2⟩⟩
  rw [eq]

theorem umber_sum (cap : N≤(2^b)^(j+1)) :
    (∑ z∈umberSet N b,N/z)≤2^j*N := by
  rw [umber_multiples]
  have lim : ∀i∈range N, (umberDiv (i+1) b).card≤2^j :=
    fun i mem => umber_divisors (Nat.succ_pos _) (le_trans (show i+1≤N from mem_range.mp mem) cap)
  simpa only [sum_const,card_range,smul_eq_mul,mul_comm N] using sum_le_sum lim

#print axioms umber_multiples
#print axioms umber_sum

end FiveSeedForest
