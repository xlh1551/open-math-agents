import FermatBothSeedMatching

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def exceptionalPrime (a : ℕ) := 2*5^a-1
def exceptionalExponents (e : ℕ) := (Finset.range (e/2+1)).filter (fun a =>
  0<a ∧ 2*a*(a.gcd e)<e ∧ exceptionalPrime a∣5^e+1 ∧ (exceptionalPrime a).Prime)
def exceptionalRoots (e : ℕ) := (exceptionalExponents e).image exceptionalPrime

private theorem prime_inj : Function.Injective exceptionalPrime := by
  intro a b h
  dsimp [exceptionalPrime] at h
  have pa := Nat.one_le_pow a 5 (by decide)
  have pb := Nat.one_le_pow b 5 (by decide)
  exact Nat.pow_right_injective (by decide : 2≤5) (by omega : 5^a=5^b)

theorem exceptional_iff {s e : ℕ} : s∈exceptionalRoots e ↔
    s.Prime ∧ s∣5^e+1 ∧ ∃ a : ℕ, s+1=2*5^a := by
  constructor
  · intro hm
    obtain ⟨a,am,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_,_,_,dv,sp⟩ := Finset.mem_filter.mp am
    exact ⟨sp,dv,a,by dsimp [exceptionalPrime]; have := Nat.one_le_pow a 5 (by decide); omega⟩
  · rintro ⟨sp,sd,a,eq⟩
    have ap : 0<a := by by_contra! no; rw [Nat.eq_zero_of_le_zero no,pow_zero] at eq; have := sp.two_le; omega
    have size := quinary_size sp eq sd
    have gp := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a e) ap
    have lower := Nat.le_mul_of_pos_right (2*a) gp
    have ident : exceptionalPrime a=s := by dsimp [exceptionalPrime]; omega
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ap,size,ident ▸ sd,ident ▸ sp⟩,ident⟩

theorem corrected_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let U := bothSeeds n
    let X := exceptionalRoots (n.factorization 5)
    (∃ f : ℕ → ℕ, Set.InjOn f (↑(U\X) : Set ℕ) ∧ ∀ s∈U\X, f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧
    U.card ≤ (outside n).card+X.card ∧ 2*U.card+2≤padicValNat 2 n+X.card ∧
    (∑ a∈exceptionalExponents (n.factorization 5),a)≤n.factorization 5 := by
  classical
  let e := n.factorization 5
  let B := bothSeeds n
  let X := exceptionalRoots e
  let G := B \ X
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,_,s7,s8⟩ := facts hP (hK5 _) E
  obtain ⟨p,t,pp,pr,pd,pseed,_,tp,tr,te,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pseed
  have tm := s1 3 Nat.prime_three (by decide) (by decide) p pm (by omega)
  have ev : Even e := by
    by_contra no
    have odd := Nat.not_even_iff_odd.mp no
    have th : 3∣1+5^e := (show 3∣5+1 by decide).trans (by simpa only [one_pow,Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow 5 1)
    exact s8 3 Nat.prime_three (by decide) (by decide) th p pm (by omega)
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have five := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have ep := Nat.prime_five.factorization_pos_of_dvd h.2.ne' five
  have base {s : ℕ} (mem : s∈B) : s∈simple n ∧ s%4=1 := by
    rcases Finset.mem_union.mp mem with hb|ha
    · obtain ⟨sp,sd,_⟩ := Nat.mem_primeFactors.mp hb
      have ne : s≠2 := by rintro rfl; have := dvd_pow_self 2 mp.ne'; change 2∣2^(padicValNat 2 n)+1 at sd; omega
      obtain ⟨k,hk⟩ := four
      have seed : s∣(2^k)^(2^2)+1 := by
        change s∣2^(padicValNat 2 n)+1 at sd
        rw [hk,Nat.mul_comm 4 k,pow_mul] at sd
        exact sd
      obtain ⟨j,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt sp ne seed
      change s=j*8+1 at eq
      exact ⟨s2 s sp ne (by simp only [Finset.mem_singleton]; have := sp.two_le; omega) sd,by omega⟩
    · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
      obtain ⟨sp,sd,_⟩ := Nat.mem_primeFactors.mp mem
      have no5 : s≠5 := by rintro rfl; have := dvd_pow_self 5 ep.ne'; omega
      obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ev
      have seed : s∣(5^k)^(2^1)+1 := by
        change s∣5^e+1 at sd
        rw [hk,Nat.mul_comm 2 k,pow_mul] at sd
        exact sd
      obtain ⟨j,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt sp ne seed
      change s=j*4+1 at eq
      exact ⟨s7 s sp ne (by simpa only [Finset.mem_singleton] using no5) (by simpa only [Nat.add_comm 1] using sd),by omega⟩
  obtain ⟨⟨f0,_,first⟩,_,_⟩ := whole_seed_matching h hs four
  have pick {s : ℕ} (sg : s∈G) : ∃ q∈outside n, q∣s+1 := by
    obtain ⟨sm,fresh⟩ := Finset.mem_sdiff.mp sg
    by_cases hb : s∈binary n
    · exact ⟨f0 s,(first s hb).1,(first s hb).2.1⟩
    have ha := (Finset.mem_union.mp sm).resolve_left hb
    have sd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase ha)
    obtain ⟨parent,s8res⟩ := base sm
    have advance {q : ℕ} (qp : q.Prime) (q2 : q≠2) (q3 : q≠3) (q5 : q≠5) (edge : q∣s+1) :
        q∈outside n := by
      have skip : q∉({5}:Finset ℕ) := by simpa using q5
      have qm := s1 q qp q2 skip s parent edge
      have bin := fun hit => s4 q qp q2 skip hit s parent edge
      have red := (source_parity h hs pr pp pseed qm q3 (fun same => bin (same ▸ pseed))).1
      exact Finset.mem_filter.mpr ⟨qm,red,bin,fun hit => s8 q qp q2 skip (by simpa only [Nat.add_comm 1] using hit) s parent edge⟩
    have same : s≠p := by
      rintro rfl
      exact hb (Nat.mem_primeFactors.mpr ⟨pp,pseed,Nat.succ_ne_zero _⟩)
    let u := (s+1)/2
    have ue : s+1=2*u ∧ ¬2∣u := by dsimp [u]; omega
    have pos : u≠0 := by omega
    have nonone : ordCompl[5] u≠1 := by
      intro one
      have de := Nat.ordProj_mul_ordCompl_eq_self u 5
      change 5^(u.factorization 5)*ordCompl[5] u=u at de
      rw [one,mul_one] at de
      exact fresh (exceptional_iff.mpr ⟨(hP s parent).1,sd,_,by rw [de]; exact ue.1⟩)
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd nonone
    have du := qd.trans (Nat.ordCompl_dvd u 5)
    have edge := du.trans (ue.1 ▸ dvd_mul_left u 2)
    have q3 : q≠3 := fun eq => same (s3 3 Nat.prime_three (by decide) (by decide) s parent p pm (eq ▸ edge) (by omega))
    exact ⟨q,advance qp (fun eq => ue.2 (eq ▸ du)) q3
      (fun eq => Nat.not_dvd_ordCompl Nat.prime_five pos (eq ▸ qd)) edge,edge⟩
  let f (s : ℕ) := if hm : s∈G then (pick hm).choose else 0
  have spec {s : ℕ} (hm : s∈G) : f s∈outside n ∧ f s∣s+1 := by
    rw [show f s=(pick hm).choose from dif_pos hm]; exact (pick hm).choose_spec
  have inj : Set.InjOn f G := by
    intro s sm u um eq
    have fm := (Finset.mem_filter.mp (spec um).1).1
    have fst := (spec sm).2
    rw [eq] at fst
    exact s3 _ (hP _ fm).1 (hP _ fm).2 (Finset.mem_filter.mp fm).2 s (base (Finset.mem_sdiff.mp sm).1).1
      u (base (Finset.mem_sdiff.mp um).1).1 fst (spec um).2
  have card := Finset.card_le_card_of_injOn f (fun s (hm : s∈G) => (spec hm).1) inj
  have disj : Disjoint B (outside n) := by
    apply Finset.disjoint_left.mpr
    intro s bs os
    obtain ⟨_,_,nb,nq⟩ := Finset.mem_filter.mp os
    rcases Finset.mem_union.mp bs with mem|mem
    · exact nb (Nat.dvd_of_mem_primeFactors mem)
    · exact nq (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase mem))
  have subset : insert 3 (B ∪ outside n) ⊆ simple n := Finset.insert_subset tm
    (Finset.union_subset (fun _ hm => (base hm).1) (Finset.filter_subset ..))
  have fresh : 3∉B∪outside n := by
    intro hm
    rcases Finset.mem_union.mp hm with hb|ho
    · have := (base hb).2; omega
    · have z := (Finset.mem_filter.mp ho).2.1; omega
  have room := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem fresh,Finset.card_union_of_disjoint disj] at room
  have sub : X⊆B := by
    intro s mem
    obtain ⟨sp,sd,a,eq⟩ := exceptional_iff.mp mem
    have ne : s≠2 := by rintro rfl; omega
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨sp,sd,Nat.succ_ne_zero _⟩⟩)
  have sizes := Finset.card_sdiff_add_card_eq_card sub
  change G.card+X.card=B.card at sizes
  have exp1 : n.factorization 3=1 := by
    have dv := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp tm).1)
    have lo := Nat.prime_three.factorization_pos_of_dvd h.2.ne' dv
    have hi : ¬2≤n.factorization 3 := fun big => (by decide : 3≠5) ((hs 3).mp
      ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
    omega
  have budget := OddFiveSeeds.odd_prime_count_le_two_exponent h (by rw [exp1]; decide)
  have fivem : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_five,five,h.2.ne'⟩⟩
  have eqS : (n.primeFactors.erase 2).erase 5=simple n := by ext x; simp [simple,and_comm]
  have sc := Finset.card_erase_add_one fivem
  rw [eqS] at sc
  have toll : (∑ a∈exceptionalExponents e,a)≤e := by
    let w := fun s : ℕ => (s+1).factorization 5
    have val (a : ℕ) : w (exceptionalPrime a)=a := by
      have eq : exceptionalPrime a+1=2*5^a := by dsimp [exceptionalPrime]; have := Nat.one_le_pow a 5 (by decide); omega
      dsimp [w]; rw [eq,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2),zero_add,Nat.factorization_pow_self Nat.prime_five]
    calc ∑ a∈exceptionalExponents e,a = ∑ s∈X,w s := by
            dsimp only [X,exceptionalRoots]
            rw [Finset.sum_image prime_inj.injOn]; simp_rw [val]
         _ ≤ ∑ s∈simple n,w s := Finset.sum_le_sum_of_subset_of_nonneg (fun s sm => (base (sub sm)).1) (fun _ _ _ => Nat.zero_le _)
         _ = e := five_accounting h hs four
  change (∃ f : ℕ → ℕ, Set.InjOn f (↑G : Set ℕ) ∧ ∀ s∈G, f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧
    B.card≤(outside n).card+X.card ∧ 2*B.card+2≤padicValNat 2 n+X.card ∧ _
  refine ⟨⟨f,inj,?_⟩,by omega,by omega,toll⟩
  intro s sm
  obtain ⟨fm,edge⟩ := spec sm
  have parent := (base (Finset.mem_sdiff.mp sm).1).2
  have child := (hP (f s) (Finset.mem_filter.mp fm).1).1
  have odd := child.odd_of_ne_two (hP _ (Finset.mem_filter.mp fm).1).2
  have half : f s∣(s+1)/2 := by
    have co := Nat.coprime_two_right.mpr odd
    have eq : s+1=((s+1)/2)*2 := by omega
    conv at edge => rhs; rw [eq]
    exact co.dvd_of_dvd_mul_right edge
  have le := Nat.le_of_dvd (by have := (hP _ (base (Finset.mem_sdiff.mp sm).1).1).1.two_le; omega : 0<(s+1)/2) half
  have := (hP _ (base (Finset.mem_sdiff.mp sm).1).1).1.two_le
  exact ⟨fm,edge,by omega⟩


#print axioms exceptional_iff
#print axioms corrected_matching
end FermatSuccessor
