import LantanaBoth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lantana_near {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    (2^bayWidth d-d)*2^bayHeight d≤2*2^bayWidth d := by
  let e := padicValNat 2 n
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  rw [ht] at bad
  have single := (camellia_odd F mm least odd dvd proper bad).1
  have near := sage_single F mm least single
  rwa [val,←w,←ht] at near

theorem lantana_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p*r) (proper : 1<r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    2^(u+r)≤7*p → 4*h+Nat.log 2 e≤e+15 := by
  intro e j h u win
  by_contra no
  have bad : e+15<4*h+Nat.log 2 e := Nat.lt_of_not_ge no
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  have rr := kalmia_factor res (no_five_index D) fac proper
  have ht : 4*h≤e+1 := fern_candidate D free
  have pe : p≤e := Nat.le_of_dvd (by omega : 0<e) ⟨r,fac⟩
  have large : 65536≤e := ((iris_candidate D free).resolve_left no).1
  obtain ⟨q,C,H,exactq⟩ := (kalmia_data D free pp fac proper win).resolve_left no
  obtain ⟨_,path,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨_,df,eight⟩ := jade_small_mod dv (kalmia_limit H).1
  have dm := df.of_dvd (show 5∣15 by decide)
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  obtain ⟨span,room,deep⟩ := lantana_room large pe win (j:=j) rfl ht bad
  obtain ⟨_,lim⟩ := lantana_size (kalmia_small H bad (by omega)) win fac proper.le
  exact lantana_both H exactq fac odd ou oh (wattle_ivy path) eight dm
    (lantana_near D free bad) span room deep lim rr ht

#print axioms lantana_near
#print axioms lantana_data

end FiveSeedForest
