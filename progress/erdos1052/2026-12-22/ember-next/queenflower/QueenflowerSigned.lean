import QueenflowerLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

attribute [local irreducible] quillSamples quillAll in
theorem queenflower_bound (bad : PoppyBad e d)
    (D : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (split : u=2*w+t) (odd : Odd Q) (op : Odd P)
    (ps : P.natAbs≤2^L) (qs : Q≤2^L) (md : P*q ≡ Q [ZMOD 2^w]) :
    324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  by_cases sp : 0<w/(g+t+1)
  · exact quercus_quill (by omega)
      (queenflower_lower bad D (quill_sample (quinoa_path bad)) split odd op ps qs md) sp
  rw [Nat.eq_zero_of_not_pos sp,Nat.log_zero_right]
  omega

theorem queenflower_signed (bad : PoppyBad e d)
    (D : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (split : u=2*w+t) (op : Odd P) (ps : P.natAbs≤2^L)
    (size : δ.natAbs≤2^L) (md : P*q ≡ δ [ZMOD 2^w]) :
    324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  by_cases wp : w=0
  · simp [wp]
  have oq : q%8=1 := (sweetpea_margin D (by have := Nat.odd_iff.mp D.odd;omega)).1
  have parity : P*q%2=δ%2 := md.of_dvd (pow_dvd_pow _ (show 1≤w by omega))
  rw [Int.mul_emod,Int.odd_iff.mp op,one_mul,Int.emod_emod] at parity
  have od : Odd δ.natAbs := Nat.odd_iff.mpr (by omega)
  by_cases pos : 0≤δ
  · exact queenflower_bound bad D split od op ps size (by rw [show (δ.natAbs:ℤ)=δ by omega];exact md)
  have nop : Odd (-P) := Int.odd_iff.mpr (by have := Int.odd_iff.mp op;omega)
  apply queenflower_bound bad D split od nop (by rwa [Int.natAbs_neg]) size
  rw [neg_mul,show (δ.natAbs:ℤ) = -δ by omega]
  exact md.neg

#print axioms queenflower_bound
#print axioms queenflower_signed

end FiveSeedForest
