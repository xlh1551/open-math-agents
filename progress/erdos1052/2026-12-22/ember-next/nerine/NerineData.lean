import NerineSmall

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem nerine_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    let s := Nat.log 2 e
    s+10≤max (2*u) (u+g) ∧
    (e<2*j → s+11≤max (2*u) (u+g) ∧ 8*h+s+14≤2*e ∧
      (g≤s+1 → u+8≤g ∧ s+14≤u+g)) := by
  intro e j h u g s
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ht := fern_candidate D free
  obtain ⟨mers,hp,oddh⟩ := camellia_leaf D free
  have oh := Nat.odd_iff.mp oddh
  have five := no_five_index D
  have ep : e=p^2 := fac
  by_cases large : 361≤e
  · have no17 := nerine_no17 res five hp
    obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
    have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
    rw [cost] at no17 ht oh
    have result := nerine_mixed F mm least prime odd res five dvd large pp fac oh ht no17
    rw [←w,←cost] at result
    exact result
  have low : 25≤g := nerine_small pp (by omega) ep res five oh ht hp mers
  have pow := Nat.pow_log_le_self 2 (show e≠0 by omega)
  have cap : s<9 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^(Nat.log 2 e)<2^9 by omega)
  unfold g at low ⊢
  omega

theorem nerine_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    e<2*j → 8*h+Nat.log 2 e+14≤2*e := by
  intro e j h high
  exact ((nerine_data D free pp fac).2 high).2.1

#print axioms nerine_data
#print axioms nerine_height

end FiveSeedForest
