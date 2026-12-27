import AdonisCheck

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {H T d e h k m n : ℕ} {xs : List ℕ}

open FiveNoFive FiveSuccessorCatalog

-- The single-leaf and phase proofs are adapted from LotusPhase.
theorem ado_single (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀p∈F.nodes,m≤p) (odd : Odd e) (dvd : F.value∣2^e+1)
    (high : 3*e+40≤13*F.cost m) :
    ∀ p∈F.leaves, p=m := by
  have proper : F.value<2^e+1 := by
    have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  intro p pm
  by_contra ne
  rcases le_or_gt (2*F.width) e with narrow|wide
  · have := (peony_multiple F mm least dvd narrow pm ne).2
    omega
  exact (Nat.not_lt.mpr high) (nettle_multiple_height F mm least dvd proper wide pm ne)

theorem ado_phase {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (high : 3*padicValNat 2 n+40≤13*bayHeight d) : bayHeight d%4=1 := by
  obtain ⟨F,m,_,val,_,mm,least,prime,_,ht,eq⟩ := camellia_decode D free
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have dvd : F.value∣2^(padicValNat 2 n)+1 := by rw [val];exact free.2.1
  have big := nettle_value_large F mm least
  rw [ht] at high
  have single := ado_single F mm least odd dvd high
  have path := (nettle_path F mm single big).2
  have root := (camellia_mod (wattle_path F prime mm single big odd dvd)).1
  have five := iris_node_five F mm single path prime (by omega) mm
  have rem := nerine_cycle (bayHeight d)
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  have pos : 0<2^bayHeight d := by positivity
  by_contra no
  rw [show bayHeight d%4=3 by omega] at rem
  omega

theorem ado_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (check : adoCheck k H xs=true) (phase : H%4=1)
    (large : 13*T+160≤padicValNat 2 n)
    (low : 4*H+T≤padicValNat 2 n+16*xs.length)
    (high : padicValNat 2 n+1<4*H+16) :
    4*bayHeight d+T≤padicValNat 2 n := by
  by_contra bad
  have res := ado_phase D free (by omega)
  have top := fern_candidate D free
  have le : bayHeight d≤H := by omega
  have bound := ado_bound check phase res (camellia_leaf D free).2.1 le
  omega

#print axioms ado_single
#print axioms ado_phase
#print axioms ado_height

end FiveSeedForest
