import YuccaComposite

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ZephyrLocal (p : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ {x y : ℕ}, x ≡ y [MOD p] → f x=f y

theorem zephyr_affine {f : ℕ → ℚ} (hp : 0<p) (co : Nat.Coprime p M)
    (per : ZephyrLocal p f) (i : ℕ) :
    ∑ j∈range p, f (j*M+i) = ∑ j∈range p, f j := by
  let h := fun j => (j*M+i)%p
  have maps : Set.MapsTo h ↑(range p) ↑(range p) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  have inj : Set.InjOn h ↑(range p) := by
    intro a ha b hb eq
    exact (Nat.ModEq.cancel_right_of_coprime co
      (Nat.ModEq.add_right_cancel' i (show a*M+i ≡ b*M+i [MOD p] from eq))).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  exact sum_nbij h (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)) inj
    (surjOn_of_injOn_of_card_le h maps inj le_rfl) (fun _ _ => per (Nat.mod_modEq _ _).symm)

theorem zephyr_blocks (f : ℕ → ℚ) (n M : ℕ) :
    ∑ x∈range (n*M), f x = ∑ i∈range M, ∑ j∈range n, f (j*M+i) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem zephyr_combine {f g : ℕ → ℚ} (hp : 0<p) (co : Nat.Coprime p M)
    (fp : ZephyrLocal p f) (gm : ZephyrLocal M g) :
    ∑ x∈range (p*M), f x*g x = (∑ x∈range p, f x)*(∑ i∈range M, g i) := by
  rw [zephyr_blocks,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←zephyr_affine hp co fp i,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [gm (show j*M+i ≡ i [MOD M] from Nat.add_modEq_right_iff.mpr (dvd_mul_left M j))]

#print axioms zephyr_affine
#print axioms zephyr_blocks
#print axioms zephyr_combine

end FiveSeedForest
