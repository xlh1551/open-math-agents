import FermatWholeSeedMatching
import FermatSmallFiveExponents

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def bothSeeds (n : ℕ) := binary n ∪ (5^(n.factorization 5)+1).primeFactors.erase 2

/-- When the five-seed has no prime of the form 2·5^a−1, all odd
prime factors of both initial values simultaneously receive new partners. -/
theorem both_seed_matching_of_no_terminal {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (safe : ∀ s a : ℕ, s.Prime → s+1=2*5^a → Even (n.factorization 5) → ¬s∣5^(n.factorization 5)+1) :
    (∃ f : ℕ → ℕ, Set.InjOn f (bothSeeds n) ∧ ∀ s∈bothSeeds n, f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧
    (bothSeeds n).card≤(outside n).card ∧ 2*(bothSeeds n).card+1≤(simple n).card := by
  classical
  let e := n.factorization 5
  let B := bothSeeds n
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
  have pick {s : ℕ} (sm : s∈B) : ∃ q∈outside n, q∣s+1 := by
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
      exact safe s _ (hP s parent).1 (by rw [de]; exact ue.1) ev sd
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd nonone
    have du := qd.trans (Nat.ordCompl_dvd u 5)
    have edge := du.trans (ue.1 ▸ dvd_mul_left u 2)
    have q3 : q≠3 := fun eq => same (s3 3 Nat.prime_three (by decide) (by decide) s parent p pm (eq ▸ edge) (by omega))
    exact ⟨q,advance qp (fun eq => ue.2 (eq ▸ du)) q3
      (fun eq => Nat.not_dvd_ordCompl Nat.prime_five pos (eq ▸ qd)) edge,edge⟩
  let f (s : ℕ) := if hm : s∈B then (pick hm).choose else 0
  have spec {s : ℕ} (hm : s∈B) : f s∈outside n ∧ f s∣s+1 := by
    rw [show f s=(pick hm).choose from dif_pos hm]; exact (pick hm).choose_spec
  have inj : Set.InjOn f B := by
    intro s sm u um eq
    have fm := (Finset.mem_filter.mp (spec um).1).1
    have fst := (spec sm).2
    rw [eq] at fst
    exact s3 _ (hP _ fm).1 (hP _ fm).2 (Finset.mem_filter.mp fm).2 s (base sm).1
      u (base um).1 fst (spec um).2
  have card := Finset.card_le_card_of_injOn f (fun s (hm : s∈B) => (spec hm).1) inj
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
  refine ⟨⟨f,inj,?_⟩,card,by change 2*B.card+1≤_; omega⟩
  intro s sm
  obtain ⟨fm,edge⟩ := spec sm
  have parent := (base sm).2
  have child := (hP (f s) (Finset.mem_filter.mp fm).1).1
  have odd := child.odd_of_ne_two (hP _ (Finset.mem_filter.mp fm).1).2
  have half : f s∣(s+1)/2 := by
    have co := Nat.coprime_two_right.mpr odd
    have eq : s+1=((s+1)/2)*2 := by omega
    conv at edge => rhs; rw [eq]
    exact co.dvd_of_dvd_mul_right edge
  have le := Nat.le_of_dvd (by have := (hP _ (base sm).1).1.two_le; omega : 0<(s+1)/2) half
  have := (hP _ (base sm).1).1.two_le
  exact ⟨fm,edge,by omega⟩

/-- Whenever the odd part of the five-exponent is small enough, all odd
prime factors of both initial values simultaneously receive new partners. -/
theorem both_seed_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (small : ordCompl[2] (n.factorization 5)≤2^((n.factorization 5).factorization 2-1)) :
    (∃ f : ℕ → ℕ, Set.InjOn f (bothSeeds n) ∧ ∀ s∈bothSeeds n, f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧
    (bothSeeds n).card≤(outside n).card ∧ 2*(bothSeeds n).card+1≤(simple n).card := by
  exact both_seed_matching_of_no_terminal h hs four (fun _ _ sp pure ev sd =>
    (Nat.not_lt_of_ge small) (quinary_odd_part sp pure sd ev))

private theorem simple_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    (simple n).card+1≤padicValNat 2 n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,three,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have vp := Nat.prime_three.factorization_pos_of_dvd h.2.ne' three
  have no : ¬2≤n.factorization 3 := fun more => (by decide : 3≠5) ((hs 3).mp
    ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr more⟩)
  have single : n.factorization 3=1 := by omega
  have odd := OddFiveSeeds.odd_prime_count_le_two_exponent h (by rw [single]; decide)
  have mem : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five,(show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2),h.2.ne'⟩⟩
  have eq : simple n=(n.primeFactors.erase 2).erase 5 := by ext x; simp [simple, and_comm]
  rw [eq,Finset.card_erase_add_one mem]
  exact odd

/-- Bounds on the number of initial primes solely in terms of m. -/
theorem two_exponent_counts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    2*(binary n).card+2≤padicValNat 2 n ∧
    (ordCompl[2] (n.factorization 5)≤2^((n.factorization 5).factorization 2-1) →
      2*(bothSeeds n).card+2≤padicValNat 2 n) := by
  have all := simple_count h hs four
  have bin := (whole_seed_matching h hs four).2.2
  refine ⟨by omega,?_⟩
  intro small
  have more := (both_seed_matching h hs four small).2.2
  omega

/-- Every even five-exponent below the exact arithmetic threshold
gives a simultaneous matching, including exponents with large odd part. -/
theorem small_five_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (cap : n.factorization 5<312) :
    (∃ f : ℕ → ℕ, Set.InjOn f (bothSeeds n) ∧ ∀ s∈bothSeeds n, f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧
    2*(bothSeeds n).card+2≤padicValNat 2 n := by
  obtain ⟨inj,_,space⟩ := both_seed_matching_of_no_terminal h hs four (fun _ _ sp pure ev sd =>
    (Nat.not_le_of_gt cap) (first_quinary_terminal sp pure sd ev))
  have count := simple_count h hs four
  exact ⟨inj,by omega⟩

#print axioms small_five_matching
#print axioms both_seed_matching_of_no_terminal
#print axioms two_exponent_counts
#print axioms both_seed_matching
end FermatSuccessor
