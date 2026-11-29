import FiveWeightBlock1
import FiveWeightBlock33
import FiveWeightBlock65
import FiveWeightBlock97
import FiveWeightBlock129
import FiveWeightBlock161
import FiveWeightBlock193
import FiveWeightBlock225
import FiveWeightBlock257
import FiveWeightBlock289
import FiveWeightBlock321
import FiveWeightBlock353
import FiveWeightBlock385
import FiveWeightBlock417
import FiveWeightBlock449
import FiveWeightBlock481
import FiveWeightBlock513
import FiveWeightBlock545
import FiveWeightBlock577
import FiveWeightBlock609
import FiveWeightBlock641
import FiveWeightBlock673
import FiveWeightBlock705
import FiveWeightBlock737
import FiveWeightBlock769
import FiveWeightBlock801
import FiveWeightBlock833
import FiveWeightBlock865
import FiveWeightBlock897
import FiveWeightBlock929
import FiveWeightBlock961
import FiveWeightBlock993

namespace FermatSuccessor

theorem excluded_weights_1024 {a n : ℕ} (cap : a≤1024)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (sp : (exceptionalPrime a).Prime) : ¬exceptionalPrime a∣5^(n.factorization 5)+1 := by
  have pos : 0<a := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no] at sp
    exact (by decide : ¬Nat.Prime (2*5^0-1)) sp
  have row : ∃ cert, checkWeight a cert=true := by
    by_cases h32 : a≤32
    · exact weight_block_1 (by omega) h32
    by_cases h64 : a≤64
    · exact weight_block_33 (by omega) h64
    by_cases h96 : a≤96
    · exact weight_block_65 (by omega) h96
    by_cases h128 : a≤128
    · exact weight_block_97 (by omega) h128
    by_cases h160 : a≤160
    · exact weight_block_129 (by omega) h160
    by_cases h192 : a≤192
    · exact weight_block_161 (by omega) h192
    by_cases h224 : a≤224
    · exact weight_block_193 (by omega) h224
    by_cases h256 : a≤256
    · exact weight_block_225 (by omega) h256
    by_cases h288 : a≤288
    · exact weight_block_257 (by omega) h288
    by_cases h320 : a≤320
    · exact weight_block_289 (by omega) h320
    by_cases h352 : a≤352
    · exact weight_block_321 (by omega) h352
    by_cases h384 : a≤384
    · exact weight_block_353 (by omega) h384
    by_cases h416 : a≤416
    · exact weight_block_385 (by omega) h416
    by_cases h448 : a≤448
    · exact weight_block_417 (by omega) h448
    by_cases h480 : a≤480
    · exact weight_block_449 (by omega) h480
    by_cases h512 : a≤512
    · exact weight_block_481 (by omega) h512
    by_cases h544 : a≤544
    · exact weight_block_513 (by omega) h544
    by_cases h576 : a≤576
    · exact weight_block_545 (by omega) h576
    by_cases h608 : a≤608
    · exact weight_block_577 (by omega) h608
    by_cases h640 : a≤640
    · exact weight_block_609 (by omega) h640
    by_cases h672 : a≤672
    · exact weight_block_641 (by omega) h672
    by_cases h704 : a≤704
    · exact weight_block_673 (by omega) h704
    by_cases h736 : a≤736
    · exact weight_block_705 (by omega) h736
    by_cases h768 : a≤768
    · exact weight_block_737 (by omega) h768
    by_cases h800 : a≤800
    · exact weight_block_769 (by omega) h800
    by_cases h832 : a≤832
    · exact weight_block_801 (by omega) h832
    by_cases h864 : a≤864
    · exact weight_block_833 (by omega) h864
    by_cases h896 : a≤896
    · exact weight_block_865 (by omega) h896
    by_cases h928 : a≤928
    · exact weight_block_897 (by omega) h928
    by_cases h960 : a≤960
    · exact weight_block_929 (by omega) h960
    by_cases h992 : a≤992
    · exact weight_block_961 (by omega) h992
    exact weight_block_993 (by omega) cap
  obtain ⟨cert,ok⟩ := row
  exact checkWeight_sound ok h hs four sp

/-- Every odd prime of either initial value forces a distinct smaller prime
outside both values throughout this range of the five-exponent. -/
theorem matching_through_2101250 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (cap : n.factorization 5≤2101250) :
    (∃ f : ℕ → ℕ, Set.InjOn f (bothSeeds n) ∧ ∀ s∈bothSeeds n,
      f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧ 2*(bothSeeds n).card+2≤padicValNat 2 n := by
  have empty : exceptionalRoots (n.factorization 5)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p mem
    obtain ⟨sp,dv,a,eq⟩ := exceptional_iff.mp mem
    have bound := (exception_quadratic sp eq dv).2
    have small : a≤1024 := by
      by_contra! big
      have sq := Nat.mul_self_le_mul_self big
      nlinarith only [sq,bound,cap]
    have same : exceptionalPrime a=p := by dsimp [exceptionalPrime]; omega
    exact excluded_weights_1024 small h hs four (same ▸ sp) (same ▸ dv)
  obtain ⟨inj,_,room,_⟩ := corrected_matching h hs four
  rw [empty,Finset.sdiff_empty] at inj
  rw [empty,Finset.card_empty,Nat.add_zero] at room
  exact ⟨inj,room⟩

end FermatSuccessor
