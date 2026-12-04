import FiveNoFiveCofinalHighIndexValuationTail
import FiveRepeatedFiveIndexTail

namespace FiveDirectCount

open FiveNoFive FiveSeedForest FermatSquarefree Finset

set_option maxHeartbeats 1400000 in
/-- If the source exponent profile admits both the high source power
and 625, the restricted blocks carry arbitrarily large payment at
either the source prime or two in the same matching sample. -/
theorem cofinal_single_growing_five_index_payment
    {P : ℕ → Finset ℕ → Prop} {S : Finset ℕ} {s : ℕ} {U : Set ℕ}
    {I : ℕ → Set ℕ} {e : ℕ → ℕ}
    (data : ∀ n T, P n T → Data n T) (fixed : ∀ n T, P n T → T=S)
    (mode : ∀ n T, P n T → 13∣n ∨ T={11,17,19,53,79})
    (four : ∀ n T, P n T → ∀ q∈T,q≠11 → 4∣n.factorization q)
    (profile : cofinalExponentProfile P repeatSourceExponent (repeatProfileCodes S) U I)
    (hs : s∈S) (powers : ∀ h : ℕ,s^h∈I (2*s)) (fivePower : 5^4∈I (2*s))
    (stable : ∀ q∈S.erase s,0<e q ∧ q^e q∈U)
    (absent : ∀ j : ℕ,0<j → s^j∉U)
    (F : Finset ℕ) (G : Finset (ℕ×ℕ)) (L t B J K k : ℕ)
    (supported : ∀ z∈G,z.1∈repeatProfileCodes S) :
    ∃ n T, P n T ∧ L≤padicValNat 2 n ∧
      (∀ p∈F,p∈U ↔ p∈oddComponents n T) ∧
      (∀ z∈G,z.2∈I z.1 ↔ z.2∣repeatSourceExponent n T z.1) ∧
      (∀ q∈S.erase s,n.factorization q=e q) ∧
      K+2≤(n.factorization s).factorization s ∧ k≤n.factorization s ∧
      k≤sourceTailPayment n T t 2 s ∧
      k≤(∑ d∈((padicValNat 2 n).divisors.filter (fun d => B<d)),charge (blockForest n T d) s) ∧
      (k<fiveIndexDescendantPayment n T s t J K s ∨
        k<fiveIndexDescendantPayment n T s t J K 2) := by
  classical
  let G' := insert (2*s,s^(K+2)) (insert (2*s,5^4) G)
  have code : 2*s∈repeatProfileCodes S :=
    mem_biUnion.mpr ⟨s,mem_insert_of_mem hs,mem_insert_self _ _⟩
  have supports (z : ℕ×ℕ) (hz : z∈G') : z.1∈repeatProfileCodes S := by
    rcases mem_insert.mp hz with eq|old
    · simpa only [eq] using code
    · rcases mem_insert.mp old with eq|old
      · simpa only [eq] using code
      · exact supported z old
  have sd : s∈I (2*s) := by simpa only [pow_one] using powers 1
  let C := descendantCutoffAllowance s t J+s^4+1+∑ r∈S.erase s,4*(1+r^e r)
  let H := 32*k+16*C+1
  obtain ⟨n,T,hP,hi,components,indices,stableMatch,_,growth,incoming,blocks,_⟩ :=
    cofinal_single_growing_proper_descendant_tail
      data fixed mode four profile hs sd stable absent F G' L t B J H supports
  have D := data n T hP
  have sT : s∈T := (fixed n T hP).symm ▸ hs
  have sp := ((D.repeated s).mp sT).1
  have eNonzero : n.factorization s≠0 := by dsimp [H] at growth; omega
  have matchPower := (indices (2*s,s^(K+2)) (mem_insert_self _ _)).mp (powers (K+2))
  have power : s^(K+2)∣n.factorization s := by
    simpa only [repeatSourceExponent,show (2*s)%2=0 by omega,if_pos,
      show 2*s/2=s by omega] using matchPower
  have deep := (sp.pow_dvd_iff_le_factorization eNonzero).mp power
  have matchFive := (indices (2*s,5^4) (mem_insert_of_mem (mem_insert_self _ _))).mp fivePower
  have fiveDiv : 5^4∣n.factorization s := by
    simpa only [repeatSourceExponent,show (2*s)%2=0 by omega,if_pos,
      show 2*s/2=s by omega] using matchFive
  have fiveDeep := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization eNonzero).mp fiveDiv
  have evenExp : 2∣n.factorization s := by
    by_cases eq : s=11
    · exact Nat.dvd_iff_mod_eq_zero.mpr (D.evenRepeated s sT (eq ▸ (by decide : 11%3=2)))
    · exact (by decide : 2∣4).trans (four n T hP s sT eq)
  have bound := repeated_five_index_payment_alternative (t:=t) (J:=J) D (mode n T hP) sT evenExp deep fiveDeep
  have other (r : ℕ) (hr : r∈T.erase s) : n.factorization r=e r :=
    stableMatch r (by simpa only [fixed n T hP] using hr)
  have cap := fixed_repeated_payment_allowance (t:=t) (J:=J) D sT evenExp other
  have same : T.erase s=S.erase s := congrArg (fun Q : Finset ℕ => Q.erase s) (fixed n T hP)
  have cap' : descendantCutoffAllowance s t J+s^4+(sourceFactor n s).factorization 2+
      (∑ r∈T.erase s,(sourcePayment n T r s+sourcePayment n T r 2))≤C := by
    simpa only [C,same] using cap
  have tail : k<fiveIndexDescendantPayment n T s t J K s ∨
      k<fiveIndexDescendantPayment n T s t J K 2 := by
    dsimp [H] at growth
    dsimp only at bound
    rcases bound with self|dyadic
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have kH : k≤H := by dsimp [H]; omega
  exact ⟨n,T,hP,hi,components,fun z hz => indices z (mem_insert_of_mem (mem_insert_of_mem hz)),stableMatch,
    deep,kH.trans growth,kH.trans incoming,kH.trans blocks,tail⟩

#print axioms cofinal_single_growing_five_index_payment

end FiveDirectCount
