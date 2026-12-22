import GardeniaHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem gardenia_high_edge (H : NettleUpper e d f a j h q)
    (odd : Odd e) (res : d%8=1) (third : d%3=1) (big : 25≤d)
    (near : (2^j-d)*2^h≤2*2^j) (large : 7≤h) (ht : e+1=4*h)
    (high : 2^(j-a)<2*q) : False := by
  have small := (gardenia_upper H odd res big high near).1
  have split := H.split
  have lt := H.lt
  have below := H.below
  have cap := gardenia_high_cap H res near large ht (by omega) high
  have oq := H.oq
  rcases (show j-a=1 ∨ j-a=3 ∨ j-a=5 by omega) with one|three|five
  · rw [one] at high
    rw [show j+2-2*h=2 by omega] at cap
    have eq := H.first
    rw [one,show q=3 by omega] at eq
    have md : 2^j ≡ 1 [MOD 3] := by
      rw [show j=2*h by omega,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow h
    change 2^j%3=1%3 at md
    have dl : 3∣(2^j-d)^2 := dvd_pow (by omega : 3∣2^j-d) (by decide)
    omega
  · rw [three] at high
    rw [show j+2-2*h=3 by omega] at cap
    have same := H.ex
    rw [three] at same
    have dv : 8∣2^j := pow_dvd_pow 2 (by omega : 3≤j)
    omega
  rw [five] at high
  rw [show j+2-2*h=4 by omega] at cap
  omega

theorem gardenia_side (F : NettleForest) (mm : m∈F.nodes) (least : ∀x∈F.nodes,m≤x)
    (odd : Odd e) (dvd : F.value∣2^e+1) (single : ∀p∈F.leaves,p=m)
    (large : 7≤F.cost m) (ht : e+1=4*F.cost m) : 2*F.width<e := by
  have parity := Nat.odd_iff.mp odd
  by_contra! no
  have hi : e<2*F.width := by omega
  have three : 3∣2^e+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  have proper : F.value<2^e+1 := by
    have := nettle_value_three F
    have := Nat.le_of_dvd (Nat.succ_pos _) dvd
    omega
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  obtain ⟨res,big⟩ := fern_path F path dm odd dvd
  have near := sage_single F mm least single
  obtain ⟨f,a,q,H⟩ := nettle_index F mm least dvd proper hi
  have div : 3∣f := by
    rw [←H.df] at three
    exact (Nat.prime_three.dvd_mul.mp three).resolve_left (by have := F.residue _ dm;omega)
  have high := nettle_bound F path dm H.ex H.lt div (by have := H.oq;omega) H.small
  exact gardenia_high_edge H odd res (F.residue _ dm) big near large ht high

#print axioms gardenia_high_edge
#print axioms gardenia_side

end FiveSeedForest
