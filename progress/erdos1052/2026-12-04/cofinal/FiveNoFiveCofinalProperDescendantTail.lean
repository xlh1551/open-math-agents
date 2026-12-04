import FiveRepeatedProperDescendantTail

namespace FiveDirectCount

open FiveNoFive FiveSeedForest FermatSquarefree Finset

private theorem even_seed_dyadic_cap {n s : ℕ} {S : Finset ℕ}
    (D : Data n S) (hs : s∈S) (e2 : 2∣n.factorization s) :
    (sourceFactor n s).factorization 2≤1 := by
  have odd := ((D.repeated s).mp hs).1.odd_of_ne_two ((D.repeated s).mp hs).2.1
  have res : s%4=1 ∨ s%4=3 := by have := Nat.odd_iff.mp odd; omega
  have square : s^2%4=1 := by
    rw [Nat.pow_mod]
    rcases res with h|h <;> rw [h] <;> decide
  obtain ⟨m,eq⟩ := e2
  have mod4 : s^n.factorization s%4=1 := by
    rw [eq,pow_mul,Nat.pow_mod,square,one_pow]
    decide
  have shift : sourceFactor n s%4=2 := by
    rw [sourceFactor,Nat.add_mod,mod4]
  have positive : sourceFactor n s≠0 := by unfold sourceFactor; omega
  by_contra! high
  have div : 4∣sourceFactor n s :=
    (Nat.prime_two.pow_dvd_iff_le_factorization positive).mpr high
  omega

private theorem fixed_source_payment_cap {n r q : ℕ} {S : Finset ℕ}
    (D : Data n S) (hr : r∈S) (hq : q∈insert 2 S) :
    sourcePayment n S r q≤2*sourceFactor n r := by
  classical
  have prime (p : ℕ) (hp : p∈insert 2 S) : p.Prime := (mem_insert.mp hp).elim
    (fun h => h.symm ▸ Nat.prime_two) (fun ps => ((D.repeated p).mp ps).1)
  let a := sourcePayment n S r q
  have pay : q^a≤∏ p∈insert 2 S,p^sourcePayment n S r p :=
    single_le_prod' (f:=fun p => p^sourcePayment n S r p)
      (fun p hp => Nat.one_le_pow _ _ (prime p hp).pos) hq
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (prime q hq).two_le _).trans
    (pay.trans (source_payment_product_le D (mem_insert_of_mem hr))))

set_option maxHeartbeats 1600000 in
/-- A single growing source whose exponent is divisible by its own
prime has arbitrarily large proper-descendant payment past both
cutoffs, in the same matching sample as the large-index binary input. -/
theorem cofinal_single_growing_proper_descendant_tail
    {P : ℕ → Finset ℕ → Prop} {S : Finset ℕ} {s : ℕ} {U : Set ℕ}
    {I : ℕ → Set ℕ} {e : ℕ → ℕ}
    (data : ∀ n T, P n T → Data n T) (fixed : ∀ n T, P n T → T=S)
    (mode : ∀ n T, P n T → 13∣n ∨ T={11,17,19,53,79})
    (four : ∀ n T, P n T → ∀ q∈T,q≠11 → 4∣n.factorization q)
    (profile : cofinalExponentProfile P repeatSourceExponent (repeatProfileCodes S) U I)
    (hs : s∈S) (divides : s∈I (2*s))
    (stable : ∀ q∈S.erase s,0<e q ∧ q^e q∈U)
    (absent : ∀ j : ℕ,0<j → s^j∉U)
    (F : Finset ℕ) (G : Finset (ℕ×ℕ)) (L t B J k : ℕ)
    (supported : ∀ z∈G,z.1∈repeatProfileCodes S) :
    ∃ n T, P n T ∧ L≤padicValNat 2 n ∧
      (∀ p∈F,p∈U ↔ p∈oddComponents n T) ∧
      (∀ z∈G,z.2∈I z.1 ↔ z.2∣repeatSourceExponent n T z.1) ∧
      (∀ q∈S.erase s,n.factorization q=e q) ∧
      s∣n.factorization s ∧ k≤n.factorization s ∧
      k≤sourceTailPayment n T t 2 s ∧
      k≤(∑ d∈((padicValNat 2 n).divisors.filter (fun d => B<d)),charge (blockForest n T d) s) ∧
      k<divisibleIndexDescendantTail n T s t J := by
  classical
  let A : Finset ℕ := {s}
  let G' := insert (2*s,s) G
  have code : 2*s∈repeatProfileCodes S :=
    mem_biUnion.mpr ⟨s,mem_insert_of_mem hs,mem_insert_self _ _⟩
  have supports (z : ℕ×ℕ) (hz : z∈G') : z.1∈repeatProfileCodes S := by
    rcases mem_insert.mp hz with eq|old
    · simpa only [eq] using code
    · exact supported z old
  have erase : S.erase s=S \ A := by ext q; simp [A,and_comm]
  let C := descendantCutoffAllowance s t J+s^4+1+
    ∑ r∈S.erase s,4*(1+r^e r)
  let H := 4*(k+C)+1
  obtain ⟨n,T,hP,hi,members,indices,exactFixed,growth,paths⟩ :=
    cofinal_profile_paths_from_large_binary_blocks
      data fixed mode profile (singleton_subset_iff.mpr hs) (singleton_nonempty s)
      (A:=A) (e:=e) (by rw [←erase]; exact stable)
      (by intro q hq; rw [mem_singleton.mp hq]; exact absent)
      F G' L t B H supports
  have D := data n T hP
  have sT : s∈T := (fixed n T hP).symm ▸ hs
  have s2 := ((D.repeated s).mp sT).2.1
  have me : s∈A := mem_singleton_self _
  have sd : s∣n.factorization s := by
    have known := (indices (2*s,s) (mem_insert_self _ _)).mp divides
    simpa only [repeatSourceExponent,show (2*s)%2=0 by omega,if_pos,
      show 2*s/2=s by omega] using known
  have e2 : 2∣n.factorization s := by
    by_cases h : s=11
    · apply Nat.dvd_iff_mod_eq_zero.mpr
      exact D.evenRepeated s sT (h ▸ (by decide : 11%3=2))
    · exact (by decide : 2∣4).trans (four n T hP s sT h)
  have fixedCap : (∑ r∈T.erase s,(sourcePayment n T r s+sourcePayment n T r 2))≤
      ∑ r∈S.erase s,4*(1+r^e r) := by
    have same : T.erase s=S.erase s := congrArg (fun Q : Finset ℕ => Q.erase s) (fixed n T hP)
    rw [same]
    apply sum_le_sum
    intro r hr
    have rT : r∈T := (fixed n T hP).symm ▸ (mem_erase.mp hr).2
    have left := fixed_source_payment_cap D rT (mem_insert_of_mem sT)
    have right := fixed_source_payment_cap D rT (mem_insert_self _ _)
    have bound := Nat.add_le_add left right
    rw [sourceFactor,exactFixed r (erase ▸ hr)] at bound
    omega
  have pressure := repeated_proper_descendant_tail_quarter_bound (t:=t) (J:=J) D (mode n T hP) sT e2 sd
  have allowance := even_seed_dyadic_cap D sT e2
  have high := growth s me
  have paid : k<divisibleIndexDescendantTail n T s t J := by dsimp [H,C] at high; omega
  have kH : k≤H := by dsimp [H]; omega
  obtain ⟨r,first,_⟩ := (paths s me).cases_head.resolve_left s2.symm
  have eq : r=s := mem_singleton.mp first.1.2.1
  subst r
  exact ⟨n,T,hP,hi,members,fun z hz => indices z (mem_insert_of_mem hz),
    fun r hr => exactFixed r (erase ▸ hr),sd,kH.trans high,
    kH.trans first.1.2.2,kH.trans (first.2 rfl),paid⟩

#print axioms cofinal_single_growing_proper_descendant_tail

end FiveDirectCount
