import RudbeckiaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y Z a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def sldSeq (J W L : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => W
  | n+2 => W*sldSeq J W L (n+1)+J*L*sldSeq J W L n

def sldForm (m : ℕ) (T J W L : ℤ) : ℤ :=
  J^m-T*sldSeq J W L m+T^2*(-L)^m

def sldL (m g C H T a b : ℕ) : ℤ :=
  ((m*C*T^2+4*g*b:ℕ):ℤ)-((m*H*T+4*g*a:ℕ):ℤ)

def sldDelta (m g C H T a b : ℕ) : ℕ :=
  (sldForm m T (m*C:ℕ) (m*H:ℕ) (sldL m g C H T a b)).natAbs

theorem sld_induct {P : ℕ → Prop} (zero : P 0) (one : P 1)
    (step : ∀ i, P i → P (i+1) → P (i+2)) (n : ℕ) : P n := by
  suffices P n ∧ P (n+1) from this.1
  induction n with
  | zero => exact ⟨zero,one⟩
  | succ i ih => exact ⟨ih.2,step i ih.1 ih.2⟩

theorem sld_seq_step (J W L : ℤ) (i : ℕ) :
    sldSeq J W L (i+2)=W*sldSeq J W L (i+1)+J*L*sldSeq J W L i := by
  rw [sldSeq]

#print axioms sld_induct
#print axioms sld_seq_step

end FiveSeedForest
