import CamelliaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem camellia_bound (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    u^2+(2*e-u)*(4*h)<(2*e-u)*(e+6) := by
  obtain ⟨F,m,_,val,_,mm,least,_,w,h,_⟩ := camellia_decode D free
  have := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  dsimp only
  rw [w,h]
  exact ulex_height F mm least (Or.inl odd) (by rw [val];exact free.2.1)

theorem camellia_candidate (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    let U := forest (ordinary n S) d
    let j := bayWidth d
    4*bayHeight d+Nat.log 2 e≤e+15 ∨
      (d∈U ∧ d.Prime ∧ 2048≤e ∧ 32*elmDistance e (2*j)<e ∧
       orderOf (-2 : ZMod d)=e ∧ 2*e∣d-1 ∧ 4*e<9*U.card^2) := by
  intro e U j
  obtain ⟨F,m,nodes,val,_,mm,least,prime,w,h,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dv : F.value∣2^e+1 := by rw [val];exact free.2.1
  have proper : F.value<2^e+1 := by
    have le := Nat.le_of_dvd (Nat.succ_pos _) dv
    refine lt_of_le_of_ne le ?_
    intro eq
    apply free.2.2.1
    rw [←val,eq]
    exact camellia_three D
  rw [h]
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,mem,many,large,close⟩ := camellia_odd F mm least odd dv proper (by omega)
  have near := (nettle_interval F mm least rfl rfl rfl).2.2.2.2
  have period := camellia_period odd dv near large close
  have dp := prime _ mem
  have ne : F.value≠2 := by have := F.residue _ mem;omega
  have mod := camellia_root dp ne odd period
  right
  unfold U j
  rw [w,←nodes,←val]
  exact ⟨mem,dp,large,close,period,mod,many⟩

#print axioms camellia_bound
#print axioms camellia_candidate

end FiveSeedForest
