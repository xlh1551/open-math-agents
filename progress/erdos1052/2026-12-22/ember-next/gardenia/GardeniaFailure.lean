import GardeniaRelative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_failure (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (bad : e+15<4*F.cost m+Nat.log 2 e) :
    let u := elmDistance e (2*F.width)
    let g := e+4-4*F.cost m
    32768≤e ∧ 74*u<e ∧ u^2<(2*e-u)*g ∧ u^2<(2*e-u)*(Nat.log 2 e-12) ∧
    (e<2*F.width → u≤g+2) := by
  intro u g
  have ht := fern_forest F mm least odd dvd
  have ab : u^2<(2*e-u)*g ∧ (e<2*F.width → u≤g+2) := by
    rcases le_or_gt (2*F.width) e with lo|hi
    · exact ⟨gardenia_narrow F mm least prime odd dvd lo,by omega⟩
    have proper : F.value<2^e+1 := by
      have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
      have := nettle_value_three F
      have := Nat.le_of_dvd (Nat.succ_pos _) dvd
      omega
    have single := (camellia_odd F mm least odd dvd proper bad).1
    have wide := gardenia_wide F mm least odd dvd single hi
    exact ⟨wide.2,fun _ => wide.1⟩
  obtain ⟨large,near,lim⟩ := gardenia_relative ht bad ab.1
  exact ⟨large,near,ab.1,lim,ab.2⟩

#print axioms gardenia_failure

end FiveSeedForest
