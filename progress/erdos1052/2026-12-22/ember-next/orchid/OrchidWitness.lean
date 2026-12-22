import OrchidFrame

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def OrchidBad (p : ℕ) : Prop := p.Prime ∧
  ∃ (n d : ℕ) (S : Finset ℕ), Data n S ∧ CamelliaFree n S d ∧
    padicValNat 2 n=p^2 ∧ p^2≤2*bayWidth d+Nat.log 2 (p^2)+3 ∧
    p^2+15<4*bayHeight d+Nat.log 2 (p^2)

theorem orchid_witness (bad : OrchidBad p) (sn : Nat.log 2 (p^2)<N) :
    30<p ∧ ∃ c∈orchidCodes N, OrchidFor p c := by
  obtain ⟨pp,n,d,S,D,free,fac,window,fail⟩ := bad
  let e := padicValNat 2 n
  have ep : e=p^2 := fac
  rw [←ep] at sn window fail
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at ep;omega)
  have no : ¬4*bayHeight d+Nat.log 2 e≤e+15 := by omega
  obtain ⟨large,_,_,_,low,cap,_,upper,_,_⟩ := (gardenia_data D free).resolve_left no
  change 65536≤e at large
  refine ⟨?_,?_⟩
  · by_contra! sm
    have := Nat.pow_le_pow_left sm 2
    omega
  have ht := fern_candidate D free
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  change 3≤e+4-4*bayHeight d at low
  change e+4-4*bayHeight d≤Nat.log 2 e-12 at cap
  change e<2*bayWidth d → elmDistance e (2*bayWidth d)≤e+4-4*bayHeight d+2 at upper
  rw [cost] at cap low oh ht upper
  rw [w] at upper window
  have width : elmDistance e (2*F.width)≤Nat.log 2 e+3 := by
    unfold elmDistance at upper ⊢
    omega
  have lg : 361≤e := by omega
  have single := nerine_single F mm least odd dvd lg (by omega)
  obtain ⟨_,dv⟩ := nerine_residue F mm least prime single odd res (no_five_index D) dvd lg width
  have path := wattle_path F prime mm single (nettle_value_large F mm least) odd dvd
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  exact orchid_frame H pp op ep lg dv path oh (by unfold elmDistance;omega)
    (sage_single F mm least single) ht (by omega) width rfl sn

#print axioms orchid_witness

end FiveSeedForest
