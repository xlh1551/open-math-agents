import SaffronSweep

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_split {β : ℤ} (rp : 0<R) (dv : p∣R)
    (unit : ¬(p:ℤ)∣β) (bd : β.natAbs≤B) :
    ∃ N b : ℕ, N≤2*B ∧ b<R ∧ ¬p∣b ∧ β+R*(B:ℤ)=(R:ℤ)*N+b := by
  let K := (β+R*(B:ℤ)).toNat
  have low := Nat.le_mul_of_pos_left B rp
  have eq : (K:ℤ)=β+R*(B:ℤ) := by unfold K;omega
  have high : K≤R*(2*B) := by
    rw [mul_left_comm]
    omega
  have nd := Nat.div_mul_le_self K R
  have nv : K/R≤2*B := by
    apply Nat.le_of_mul_le_mul_left _ rp
    rw [mul_comm R (K/R)]
    exact nd.trans high
  have link : β+R*(B:ℤ)=(R:ℤ)*(K/R:ℕ)+(K%R:ℕ) := by
    rw [←eq]
    exact_mod_cast (Nat.div_add_mod K R).symm
  refine ⟨K/R,K%R,nv,Nat.mod_lt K rp,?_,link⟩
  intro bad
  apply unit
  have pr : (p:ℤ)∣R := by exact_mod_cast dv
  have pb : (p:ℤ)∣(K%R:ℕ) := by exact_mod_cast bad
  rw [show β=(R:ℤ)*(K/R:ℕ)+(K%R:ℕ)-R*(B:ℤ) by omega]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left pr _) pb) (dvd_mul_of_dvd_left pr _)

theorem saffron_signed {β : ℤ} (rp : 0<R) (dv : p∣R)
    (unit : ¬(p:ℤ)∣β) (bd : β.natAbs≤B) (md : (R:ℤ)*Y ≡ β [ZMOD (2:ℤ)^n]) :
    ∃ N b : ℕ, N≤2*B ∧ b<R ∧ ¬p∣b ∧ R*(Y+B) ≡ R*N+b [MOD 2^n] := by
  obtain ⟨N,b,le,lt,no,eq⟩ := saffron_split rp dv unit bd
  refine ⟨N,b,le,lt,no,Int.natCast_modEq_iff.mp ?_⟩
  push_cast
  rw [mul_add,←eq]
  exact md.add_right _

#print axioms saffron_split
#print axioms saffron_signed

end FiveSeedForest
