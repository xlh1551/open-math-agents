import NerineForest

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_mixed (F : NettleForest) (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p)
    (prime : ∀p∈F.nodes,Nat.Prime p) (odd : Odd e) (res : e%6=1) (five : ¬5∣e)
    (dvd : F.value∣2^e+1) (large : 361≤e) (pp : p.Prime) (fac : e=p^2)
    (oh : F.cost m%2=1) (height : 4*F.cost m≤e+1) (no17 : e+4-4*F.cost m≠17) :
    let u := elmDistance e (2*F.width)
    let g := e+4-4*F.cost m
    let s := Nat.log 2 e
    s+10≤max (2*u) (u+g) ∧
    (e<2*F.width → s+11≤max (2*u) (u+g) ∧ 8*F.cost m+s+14≤2*e ∧
      (g≤s+1 → u+8≤g ∧ s+14≤u+g)) := by
  intro u g s
  have base : 8≤s := (nerine_growth large).1
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : e%8=1 := by rw [fac];exact nerine_eight op
  have eqg : g=e+4-4*F.cost m := rfl
  by_cases gap : g≤s+10
  · by_cases width : u≤s+3
    · obtain ⟨first,more⟩ := nerine_forest F mm least prime odd res five dvd large pp fac oh height gap width
      refine ⟨first,fun side => ?_⟩
      obtain ⟨a,b,c⟩ := more side
      exact ⟨a,b,fun _ => c⟩
    have up : e<2*F.width → u≤g+2 := fun high =>
      (gardenia_wide F mm least odd dvd (nerine_single F mm least odd dvd large gap) high).1
    have ou : u%2=1 := by unfold u elmDistance;omega
    have gg : g=9 ∨ 25≤g := by omega
    omega
  omega

#print axioms nerine_mixed

end FiveSeedForest
