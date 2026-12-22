import NerinePeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_single (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (odd : Odd e) (dvd : F.value∣2^e+1) (large : 361≤e)
    (gap : e+4-4*F.cost m≤Nat.log 2 e+10) : ∀p∈F.leaves,p=m := by
  intro p pm
  by_contra ne
  have grow := (nerine_growth large).2
  rcases le_or_gt (2*F.width) e with lo|hi
  · have := (peony_multiple F mm least dvd lo pm ne).2
    omega
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  have := nettle_multiple_height F mm least dvd proper hi pm ne
  omega

theorem nerine_residue (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (single : ∀p∈F.leaves,p=m)
    (odd : Odd e) (res : e%6=1) (five : ¬5∣e)
    (dvd : F.value∣2^e+1) (large : 361≤e)
    (width : elmDistance e (2*F.width)≤Nat.log 2 e+3) :
    Ivy (F.value-1) ∧ 120*e∣F.value-1 := by
  have big := nettle_value_large F mm least
  have dp := prime _ (nettle_path F mm single big).1
  have path := wattle_path F prime mm single big odd dvd
  have mod := camellia_mod path
  have ne : F.value≠2 := by omega
  have := violet_eight dp ne odd dvd
  have one : 120∣F.value-1 := by omega
  have grow := (nerine_growth large).2
  have near := (nettle_interval F mm least rfl rfl rfl).2.2.2.2
  have period := nerine_period odd dvd near large (by omega)
  have two := camellia_root dp ne odd period
  have cop : Nat.Coprime 120 e := by
    rw [show 120=2^3*3*5 by decide,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,
      Nat.coprime_pow_left_iff (by decide : 0<3)]
    exact ⟨⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by omega),
      Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)⟩,
      Nat.prime_five.coprime_iff_not_dvd.mpr five⟩
  exact ⟨wattle_ivy path,cop.mul_dvd_of_dvd_of_dvd one (dvd_trans (dvd_mul_left e 2) two)⟩

#print axioms nerine_single
#print axioms nerine_residue

end FiveSeedForest
