import TiliaEven

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tilia_shift (ap : 0<A) (per : A*F+1=2^l) (i V : ℕ) :
    2^(i+l)*V/A=2^i*V/A+2^i*(F*V) := by
  rw [pow_add,←per,show 2^i*(A*F+1)*V=2^i*V+A*(2^i*(F*V)) by ring,
    Nat.add_mul_div_left _ _ ap]

theorem tilia_period (legal : Ivy z) (ap : 0<A) (fp : 0<F) (per : A*F+1=2^l)
    (size : 2*l≤L) (cuts : ∀ i≤L, z/2^(t+(L-i))=2^i*V/A) : 15∣F*V := by
  obtain ⟨i,ip,il,ev⟩ := tilia_even ap (by have := Nat.le_mul_of_pos_right A fp;omega : A<2^l) V
  have zero := waterlily_even legal (cuts i (by omega)) ev
  have twice := dvd_pow_self 2 (show i≠0 by omega)
  have even := dvd_mul_of_dvd_left twice (F*V)
  have eq := tilia_shift ap per i V
  have other := waterlily_even legal (cuts (i+l) (by omega)) (by omega)
  apply ((by decide : Nat.Coprime 15 2).pow_right i).dvd_of_dvd_mul_left
  omega

#print axioms tilia_shift
#print axioms tilia_period

end FiveSeedForest
