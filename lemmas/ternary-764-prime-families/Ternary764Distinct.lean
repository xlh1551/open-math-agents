import Ternary764Gap
import Ternary764Composite
import Mathlib.Data.Nat.Factorization.PrimePow
namespace Ternary764
private theorem gap_between_powers {x y z k : ℕ} (lo : x^k<z) (hi : z<(x+1)^k) : y^k≠z := by
  intro eq
  by_cases le : y≤x
  · have := Nat.pow_le_pow_left le k;omega
  · have := Nat.pow_le_pow_left (show x+1≤y by omega) k;omega
private theorem skip_2 (p : ℕ) : p^2≠cofactor := gap_between_powers (x:=20110014175000859967624060120556437124401628105619088186952939611639739244226598255478590025626394333869942210754436936874012356878555154318325196857053242763028737885250593634851847) (by decide +kernel) (by decide +kernel)
private theorem skip_3 (p : ℕ) : p^3≠cofactor := gap_between_powers (x:=7395057998785540478746654154523192150608507058907102793243950112234888433701382079792576547644777446175725874932409279690) (by decide +kernel) (by decide +kernel)
private theorem skip_4 (p : ℕ) : p^4≠cofactor := gap_between_powers (x:=4484419045428388594362566236578867910818801350538970112330231338674150803735377465602461706) (by decide +kernel) (by decide +kernel)
private theorem skip_5 (p : ℕ) : p^5≠cofactor := gap_between_powers (x:=3321734756436999946721457283171733657892968373571077496706785280978451379) (by decide +kernel) (by decide +kernel)
private theorem skip_6 (p : ℕ) : p^6≠cofactor := gap_between_powers (x:=2719385592148627325433840879277846689917826956665243938499229) (by decide +kernel) (by decide +kernel)
private theorem skip_7 (p : ℕ) : p^7≠cofactor := gap_between_powers (x:=6323753965831908430827731021644569581974275044444272) (by decide +kernel) (by decide +kernel)
private theorem skip_8 (p : ℕ) : p^8≠cofactor := gap_between_powers (x:=2117644692914368152541450310068541698422757404) (by decide +kernel) (by decide +kernel)
private theorem skip_9 (p : ℕ) : p^9≠cofactor := gap_between_powers (x:=19482612595410553326740936724344983650684) (by decide +kernel) (by decide +kernel)
private theorem skip_10 (p : ℕ) : p^10≠cofactor := gap_between_powers (x:=1822562689302346040627753725207653022) (by decide +kernel) (by decide +kernel)
private theorem skip_11 (p : ℕ) : p^11≠cofactor := gap_between_powers (x:=920993989098722431403030740209459) (by decide +kernel) (by decide +kernel)
private theorem skip_12 (p : ℕ) : p^12≠cofactor := gap_between_powers (x:=1649055969986654917914539549576) (by decide +kernel) (by decide +kernel)
private theorem skip_13 (p : ℕ) : p^13≠cofactor := gap_between_powers (x:=7813267140094933334865008484) (by decide +kernel) (by decide +kernel)
private theorem skip_14 (p : ℕ) : p^14≠cofactor := gap_between_powers (x:=79522034467384625828228579) (by decide +kernel) (by decide +kernel)
private theorem skip_15 (p : ℕ) : p^15≠cofactor := gap_between_powers (x:=1492066971473872185834740) (by decide +kernel) (by decide +kernel)
private theorem skip_16 (p : ℕ) : p^16≠cofactor := gap_between_powers (x:=46017873624433888574378) (by decide +kernel) (by decide +kernel)
private theorem skip_17 (p : ℕ) : p^17≠cofactor := gap_between_powers (x:=2137042803101595419828) (by decide +kernel) (by decide +kernel)
private theorem skip_18 (p : ℕ) : p^18≠cofactor := gap_between_powers (x:=139580129658238078765) (by decide +kernel) (by decide +kernel)
private theorem skip_19 (p : ℕ) : p^19≠cofactor := gap_between_powers (x:=12149816642065112393) (by decide +kernel) (by decide +kernel)
private theorem skip_20 (p : ℕ) : p^20≠cofactor := gap_between_powers (x:=1350023218060469521) (by decide +kernel) (by decide +kernel)
private theorem skip_21 (p : ℕ) : p^21≠cofactor := gap_between_powers (x:=184923308517205891) (by decide +kernel) (by decide +kernel)
private theorem skip_22 (p : ℕ) : p^22≠cofactor := gap_between_powers (x:=30347882777859849) (by decide +kernel) (by decide +kernel)
private theorem skip_23 (p : ℕ) : p^23≠cofactor := gap_between_powers (x:=5827927221547849) (by decide +kernel) (by decide +kernel)
private theorem skip_24 (p : ℕ) : p^24≠cofactor := gap_between_powers (x:=1284155742107107) (by decide +kernel) (by decide +kernel)
private theorem skip_25 (p : ℕ) : p^25≠cofactor := gap_between_powers (x:=319354463225501) (by decide +kernel) (by decide +kernel)
private theorem skip_26 (p : ℕ) : p^26≠cofactor := gap_between_powers (x:=88392687141499) (by decide +kernel) (by decide +kernel)
private theorem skip_27 (p : ℕ) : p^27≠cofactor := gap_between_powers (x:=26908060673313) (by decide +kernel) (by decide +kernel)
private theorem skip_28 (p : ℕ) : p^28≠cofactor := gap_between_powers (x:=8917512796031) (by decide +kernel) (by decide +kernel)
private theorem skip_29 (p : ℕ) : p^29≠cofactor := gap_between_powers (x:=3189213635014) (by decide +kernel) (by decide +kernel)
private theorem skip_30 (p : ℕ) : p^30≠cofactor := gap_between_powers (x:=1221501932652) (by decide +kernel) (by decide +kernel)
private theorem skip_31 (p : ℕ) : p^31≠cofactor := gap_between_powers (x:=497730606087) (by decide +kernel) (by decide +kernel)
private theorem skip_32 (p : ℕ) : p^32≠cofactor := gap_between_powers (x:=214517769950) (by decide +kernel) (by decide +kernel)
private theorem skip_33 (p : ℕ) : p^33≠cofactor := gap_between_powers (x:=97293896923) (by decide +kernel) (by decide +kernel)
private theorem skip_34 (p : ℕ) : p^34≠cofactor := gap_between_powers (x:=46228160282) (by decide +kernel) (by decide +kernel)
private theorem skip_35 (p : ℕ) : p^35≠cofactor := gap_between_powers (x:=22918964555) (by decide +kernel) (by decide +kernel)
private theorem skip_36 (p : ℕ) : p^36≠cofactor := gap_between_powers (x:=11814403482) (by decide +kernel) (by decide +kernel)
private theorem skip_37 (p : ℕ) : p^37≠cofactor := gap_between_powers (x:=6312253805) (by decide +kernel) (by decide +kernel)
private theorem skip_38 (p : ℕ) : p^38≠cofactor := gap_between_powers (x:=3485658709) (by decide +kernel) (by decide +kernel)
private theorem skip_39 (p : ℕ) : p^39≠cofactor := gap_between_powers (x:=1984316259) (by decide +kernel) (by decide +kernel)
private theorem skip_40 (p : ℕ) : p^40≠cofactor := gap_between_powers (x:=1161904995) (by decide +kernel) (by decide +kernel)
private theorem skip_41 (p : ℕ) : p^41≠cofactor := gap_between_powers (x:=698343180) (by decide +kernel) (by decide +kernel)
private theorem skip_42 (p : ℕ) : p^42≠cofactor := gap_between_powers (x:=430027102) (by decide +kernel) (by decide +kernel)
private theorem skip_43 (p : ℕ) : p^43≠cofactor := gap_between_powers (x:=270842525) (by decide +kernel) (by decide +kernel)
private theorem skip_44 (p : ℕ) : p^44≠cofactor := gap_between_powers (x:=174206437) (by decide +kernel) (by decide +kernel)
private theorem skip_45 (p : ℕ) : p^45≠cofactor := gap_between_powers (x:=114269266) (by decide +kernel) (by decide +kernel)
theorem not_prime_power : ¬IsPrimePow cofactor := by
  intro pp
  obtain ⟨p,k,pr,pos,eq⟩ := (isPrimePow_nat_iff _).mp pp
  have pd : p∣cofactor := eq ▸ dvd_pow_self p pos.ne'
  have lower := prime_gap pr pd
  have max : k<46 := by
    by_contra! le
    have low := Nat.pow_le_pow_left (show 100000001≤p by omega) 46
    have more := Nat.pow_le_pow_right pr.pos le
    exact (not_le_of_gt (by decide +kernel : cofactor<100000001^46)) ((low.trans more).trans_eq eq)
  have one : k≠1 := by rintro rfl;rw [pow_one] at eq;exact composite (eq ▸ pr)
  have opts : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 ∨ k=42 ∨ k=43 ∨ k=44 ∨ k=45 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact skip_2 p eq
  · exact skip_3 p eq
  · exact skip_4 p eq
  · exact skip_5 p eq
  · exact skip_6 p eq
  · exact skip_7 p eq
  · exact skip_8 p eq
  · exact skip_9 p eq
  · exact skip_10 p eq
  · exact skip_11 p eq
  · exact skip_12 p eq
  · exact skip_13 p eq
  · exact skip_14 p eq
  · exact skip_15 p eq
  · exact skip_16 p eq
  · exact skip_17 p eq
  · exact skip_18 p eq
  · exact skip_19 p eq
  · exact skip_20 p eq
  · exact skip_21 p eq
  · exact skip_22 p eq
  · exact skip_23 p eq
  · exact skip_24 p eq
  · exact skip_25 p eq
  · exact skip_26 p eq
  · exact skip_27 p eq
  · exact skip_28 p eq
  · exact skip_29 p eq
  · exact skip_30 p eq
  · exact skip_31 p eq
  · exact skip_32 p eq
  · exact skip_33 p eq
  · exact skip_34 p eq
  · exact skip_35 p eq
  · exact skip_36 p eq
  · exact skip_37 p eq
  · exact skip_38 p eq
  · exact skip_39 p eq
  · exact skip_40 p eq
  · exact skip_41 p eq
  · exact skip_42 p eq
  · exact skip_43 p eq
  · exact skip_44 p eq
  · exact skip_45 p eq
theorem distinct_large_factors :
    ∃ p q : ℕ, p≠q ∧ p.Prime ∧ q.Prime ∧ 100000000<p ∧ 100000000<q ∧
      p∣cofactor ∧ q∣cofactor ∧ orderOf (3:ZMod p)=1528 ∧ orderOf (3:ZMod q)=1528 := by
  obtain ⟨p,pm,q,qm,ne⟩ := Finset.one_lt_card.mp (Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (show 2≤cofactor from big)).mp not_prime_power))
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
  exact ⟨p,q,ne,pp,qp,prime_gap pp pd,prime_gap qp qd,pd,qd,exact_order pp pd,exact_order qp qd⟩
end Ternary764
