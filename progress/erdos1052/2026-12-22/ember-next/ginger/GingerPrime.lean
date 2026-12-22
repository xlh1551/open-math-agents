import GingerNear

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ginger_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := e-2*j
    let g := e+4-4*bayHeight d
    let s := Nat.log 2 e
    u+g≤2*s+12 →
    let q := gingerQ e u
    let L := Nat.log 2 q
    let m := if (2*(L+1)+8-u%8)%8=e%8 then L+1 else L+2
    2*m=u+g ∧ PeonyLower e d j (bayHeight d) u q ∧ q%8=1 := by
  intro e j u g s bound q L m
  obtain ⟨r,v,k,H⟩ := ginger_data D free ep bad
  have eq : q=v := ginger_recover H ep.pos bound
  have mc : r=m := by
    unfold m L
    rw [eq]
    exact ginger_height_code H
  rw [eq,←mc]
  exact ⟨H.scale,H.witness.lower,H.oq⟩


theorem ginger_digits {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let u := e-2*j
    let q := gingerQ e u
    u≤Nat.log 2 e+24 → gingerLift u q j=d ∧
      ∀ i≤j, gingerLift u q i=d%2^i ∧ yuccaBits i (gingerLift u q i-1)=true := by
  intro e j u q short
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep bad
  unfold u j e at short
  have cap := H.cap
  have bound : padicValNat 2 n-2*bayWidth d+(padicValNat 2 n+4-4*bayHeight d)≤
      2*Nat.log 2 (padicValNat 2 n)+12 := by omega
  have val := ginger_recover H ep.pos bound
  change q=_ at val
  have L := H.witness.lower
  have lift (i : ℕ) (hi : i≤j) : gingerLift u q i=d%2^i := by
    rw [val]
    exact ginger_lift L.main (by have := H.far;omega)
      (Nat.odd_iff.mpr (by have := H.oq;omega)) hi
  refine ⟨(lift j le_rfl).trans (Nat.mod_eq_of_lt L.below),fun i hi => ⟨lift i hi,?_⟩⟩
  rw [lift i hi]
  by_cases small : i=0
  · subst i;rfl
  have bits := yucca_bits (ivy_base (wattle_ivy H.witness.path) i)
  have dp := L.big
  have mod := (jade_small_mod H.witness.dv (by omega)).2.2
  have ne : d%2^i≠0 := by
    intro zero
    have dvd := dvd_trans (pow_dvd_pow 2 (by omega : 1≤ i)) (Nat.dvd_of_mod_eq_zero zero)
    omega
  have pred : d-1 ≡ d%2^i-1 [MOD 2^i] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1≤d),Nat.sub_add_cancel (by omega : 1≤d%2^i)]
    exact (Nat.mod_mod _ _).symm
  unfold Nat.ModEq at pred
  rw [pred,Nat.mod_eq_of_lt (by have := Nat.mod_lt d (by positivity : 0<2^i);omega)] at bits
  exact bits

theorem ginger_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (a : ℕ) :
    let e := padicValNat 2 n
    let j := bayWidth d
    16384*e≤16384*2^a+e → 16384*2^a≤16384*e+e →
      4*bayHeight d+Nat.log 2 e≤e+15 ∨ 2*j+Nat.log 2 e+14≤e := by
  intro e j left right
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep (Nat.lt_of_not_ge ok)
  have oe := D.residue
  have := ginger_dyadic H ep.pos (by omega) left right
  right
  unfold e j
  omega

#print axioms ginger_prime
#print axioms ginger_digits
#print axioms ginger_range

end FiveSeedForest
