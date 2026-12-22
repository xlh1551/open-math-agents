import NerineData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem nerine_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    let s := Nat.log 2 e
    4*h+s≤e+15 ∨
      (17≤u ∧ (e<2*j → 2^61≤e ∧ 49≤g ∧ 27≤u ∧ u+8≤g ∧ s+14≤u+g)) := by
  intro e j h u g s
  by_cases good : 4*h+s≤e+15
  · exact Or.inl good
  obtain ⟨large,_,_,_,lo,cap,phase,_,_,_⟩ := (gardenia_data D free).resolve_left good
  change 3≤g at lo
  change g≤s-12 at cap
  change g%3≠2 at phase
  obtain ⟨base,more⟩ := nerine_data D free pp fac
  change s+10≤max (2*u) (u+g) at base
  change 65536≤e at large
  have ep : e=p^2 := fac
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at ep;omega)
  have ee : e%8=1 := by rw [ep];exact nerine_eight op
  have oh : h%2=1 := Nat.odd_iff.mp (camellia_leaf D free).2.2
  have eqg : g=e+4-4*h := rfl
  have ou : u%2=1 := by unfold u elmDistance;omega
  right
  refine ⟨?_,?_⟩
  · have gap : 9≤g := by omega
    omega
  intro high
  obtain ⟨_,ht,special⟩ := more high
  change 8*h+s+14≤2*e at ht
  obtain ⟨wide,gain⟩ := special (show g≤s+1 by omega)
  change u+8≤g at wide
  change s+14≤u+g at gain
  have gap : 49≤g := by omega
  have size : 2^61≤e := (Nat.pow_le_pow_right (by decide : 0<2) (show 61≤s by omega)).trans
    (Nat.pow_log_le_self 2 (show e≠0 by omega))
  exact ⟨size,gap,by omega,wide,gain⟩

#print axioms nerine_failure

end FiveSeedForest
