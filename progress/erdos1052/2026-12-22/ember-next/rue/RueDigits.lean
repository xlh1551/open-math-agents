import RueComplement

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem rue_digits (legal : Ivy z) (eq : z+F+1=2^(r+T)*P) (size : 10≤T)
    (lo : 2^T<c*F) (hi : 16384*(c*F)<16384*2^T+F)
    (low : 3≤c) (high : c≤15) (par : c%2=1) : False := by
  have width : 2^T=1024*2^(T-10) := by
    rw [show (1024:ℕ)=2^10 by decide,←pow_add,Nat.add_sub_of_le size]
  rw [width] at lo hi
  obtain ⟨a,b,d,e,f,g,h⟩ := rue_table
  rcases (show c=3 ∨ c=5 ∨ c=7 ∨ c=9 ∨ c=11 ∨ c=13 ∨ c=15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rue_exclude (N:=341) legal eq size (by omega) (by omega) (by decide) a
  · exact rue_exclude (N:=204) legal eq size (by omega) (by omega) (by decide) b
  · exact rue_exclude (N:=146) legal eq size (by omega) (by omega) (by decide) d
  · exact rue_exclude (N:=113) legal eq size (by omega) (by omega) (by decide) e
  · exact rue_exclude (N:=93) legal eq size (by omega) (by omega) (by decide) f
  · exact rue_exclude (N:=78) legal eq size (by omega) (by omega) (by decide) g
  · exact rue_exclude (N:=68) legal eq size (by omega) (by omega) (by decide) h

#print axioms rue_digits

end FiveSeedForest
