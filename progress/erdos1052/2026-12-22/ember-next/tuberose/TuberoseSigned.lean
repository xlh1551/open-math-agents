import TuberoseLower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

attribute [local irreducible] quillSamples quillAll in
theorem tuberose_bound (bad : PoppyBad e d)
    (D : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (bl : b≤L) (split : u=2*w+t) (odd : Odd Q) (op : Odd P)
    (ps : P.natAbs≤2^L) (qs : Q≤2^b) (md : P*q ≡ Q [ZMOD 2^w]) :
    33^b*(w/(g+t+1))≤((13500000+18*(L-b))*2^23)*40^b := by
  exact tuberose_lower bad D (quill_sample (quinoa_path bad)) quill_samples bl split odd op ps qs md

theorem tuberose_signed (bad : PoppyBad e d)
    (D : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (bl : b≤L) (split : u=2*w+t) (op : Odd P) (ps : P.natAbs≤2^L)
    (size : δ.natAbs≤2^b) (md : P*q ≡ δ [ZMOD 2^w]) :
    33^b*(w/(g+t+1))≤((13500000+18*(L-b))*2^23)*40^b := by
  by_cases wp : w=0
  · simp [wp]
  have oq : q%8=1 := (sweetpea_margin D (by have := Nat.odd_iff.mp D.odd;omega)).1
  have parity : P*q%2=δ%2 := md.of_dvd (pow_dvd_pow _ (show 1≤w by omega))
  rw [Int.mul_emod,Int.odd_iff.mp op,one_mul,Int.emod_emod] at parity
  have od : Odd δ.natAbs := Nat.odd_iff.mpr (by omega)
  by_cases pos : 0≤δ
  · exact tuberose_bound bad D bl split od op ps size (by rw [show (δ.natAbs:ℤ)=δ by omega];exact md)
  have nop : Odd (-P) := Int.odd_iff.mpr (by have := Int.odd_iff.mp op;omega)
  apply tuberose_bound bad D bl split od nop (by rwa [Int.natAbs_neg]) size
  rw [neg_mul,show (δ.natAbs:ℤ) = -δ by omega]
  exact md.neg

#print axioms tuberose_bound
#print axioms tuberose_signed

end FiveSeedForest
