import EdelGlobal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem edel_data_five (hp : 1≤X) :
    (edelPrefix (fun k => 3*k) X).card^10≤2^183*X^9 ∧
    ∀(n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
      let e := padicValNat 2 n
      e≤X → e∉edelPrefix (fun k => 3*k) X → e+32≤2*bayWidth d+5*Nat.log 2 e →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  obtain ⟨_,card,all⟩ := edel_global_five hp
  refine ⟨card,?_⟩
  intro n S d D free e hi away band
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨F,m,_,val,_,mm,least,prime,w,h,_⟩ := camellia_decode D free
  rw [w] at band
  rw [h]
  exact all e hi away odd F prime (by rw [val];exact free.2.1) m mm least band

theorem edel_data_wide (hp : 1≤X) :
    (edelPrefix (fun k => 13*k/4) X).card^40≤2^708*X^39 ∧
    ∀(n : ℕ) (S : Finset ℕ) (d : ℕ), Data n S → CamelliaFree n S d →
      let e := padicValNat 2 n
      e≤X → e∉edelPrefix (fun k => 13*k/4) X → 2*e+73≤4*bayWidth d+11*Nat.log 2 e →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  obtain ⟨_,card,all⟩ := edel_global_wide hp
  refine ⟨card,?_⟩
  intro n S d D free e hi away band
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  obtain ⟨F,m,_,val,_,mm,least,prime,w,h,_⟩ := camellia_decode D free
  rw [w] at band
  rw [h]
  exact all e hi away odd F prime (by rw [val];exact free.2.1) m mm least band

#print axioms edel_data_five
#print axioms edel_data_wide

end FiveSeedForest
