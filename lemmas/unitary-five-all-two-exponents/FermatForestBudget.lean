import FermatExceptionBound

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def heavy (n : ℕ) := (simple n).filter (fun p => p%4=3)
def pureLeaves (n : ℕ) := (simple n).filter (fun p => p+1=2*5^((p+1).factorization 5))

theorem two_accounting {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    ∑ q∈simple n,(q+1).factorization 2=padicValNat 2 n := by
  have sum := congrArg (fun a : ℕ => a.factorization 2) (prod_eq_two_mul h)
  change (∏ q∈n.primeFactors, (1+q^n.factorization q)).factorization 2 =
    (2*n).factorization 2 at sum
  rw [Nat.factorization_prod (fun p _ => by positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self,Nat.factorization_def n Nat.prime_two] at sum
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveD,h.2.ne'⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  have t0 : (1+2^n.factorization 2).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 2 pos.ne'
    omega
  have f0 : (1+5^n.factorization 5).factorization 2=1 := by
    have mod4 := (by decide : 5 ≡ 1 [MOD 4]).pow (n.factorization 5)
    simp only [one_pow,Nat.ModEq] at mod4
    have pos := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+5^n.factorization 5≠0) (by omega)
    have cap : ¬2≤(1+5^n.factorization 5).factorization 2 := by
      intro big
      have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^n.factorization 5≠0)).mpr big
      norm_num at dv
      omega
    omega
  let g := fun q => (1+q^n.factorization q).factorization 2
  change ∑q∈n.primeFactors, g q = _ at sum
  rw [←Finset.add_sum_erase _ g two] at sum
  have fm : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,five⟩
  rw [←Finset.add_sum_erase _ g fm] at sum
  change g 2=0 at t0
  change g 5=1 at f0
  rw [t0,f0,zero_add] at sum
  have total : (∑ q∈(n.primeFactors.erase 2).erase 5,g q)=padicValNat 2 n := by omega
  have setEq : simple n = (n.primeFactors.erase 2).erase 5 := by
    ext q; simp [simple,and_comm]
  rw [setEq]
  refine (Finset.sum_congr rfl ?_).trans total
  intro q hh
  obtain ⟨not5,mem⟩ := Finset.mem_erase.mp hh
  obtain ⟨not2,mem⟩ := Finset.mem_erase.mp mem
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
  have pos := qp.factorization_pos_of_dvd h.2.ne' qd
  have small : n.factorization q=1 := by
    by_contra ne
    exact not5 ((hs q).mp ⟨qp,not2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  simp only [g,small,pow_one,Nat.add_comm 1]

theorem extra_two_cost {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    (simple n).card+(heavy n).card≤padicValNat 2 n := by
  classical
  have pt (p : ℕ) (mem : p∈simple n) :
      1+(if p%4=3 then 1 else 0) ≤ (p+1).factorization 2 := by
    have odd := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp mem).1)).odd_of_ne_two (Finset.mem_erase.mp (Finset.mem_filter.mp mem).1).1
    have eo := Nat.odd_iff.mp odd
    split_ifs with rem
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by change 4∣p+1; omega)
    · exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
  have sum := Finset.sum_le_sum pt
  rw [two_accounting h hs] at sum
  simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole,
    Nat.cast_id,heavy] using sum

/-- Every simple prime congruent to one modulo four with a successor other
than twice a power of five forces a distinct outside prime. This also applies
to primes already produced in earlier generations. -/
theorem all_light_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let G := ((simple n \ heavy n) \ pureLeaves n)
    ∃ f : ℕ → ℕ, Set.InjOn f (↑G : Set ℕ) ∧ ∀ s∈G, f s∈outside n ∧ f s∣s+1 := by
  classical
  let G := ((simple n \ heavy n) \ pureLeaves n)
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,_,_,s8⟩ := facts hP (hK5 _) E
  obtain ⟨p,t,pp,pr,_,pd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  obtain ⟨⟨f0,_,first⟩,_,_⟩ := whole_seed_matching h hs four
  have parent {s : ℕ} (g : s∈G) : s∈simple n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp g).1).1
  have pick {s : ℕ} (g : s∈G) : ∃ q∈outside n, q∣s+1 := by
    have sm := parent g
    by_cases same : s=p
    · subst s
      have bm : p∈binary n := Nat.mem_primeFactors.mpr ⟨pp,pd,Nat.succ_ne_zero _⟩
      exact ⟨_,(first _ bm).1,(first _ bm).2.1⟩
    have not3 : s%4≠3 := fun eq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp g).1).2 (Finset.mem_filter.mpr ⟨sm,eq⟩)
    have odd := Nat.odd_iff.mp ((hP s sm).1.odd_of_ne_two (hP s sm).2)
    let u := (s+1)/2
    have ue : s+1=2*u ∧ ¬2∣u := by dsimp [u]; omega
    have nz : u≠0 := by omega
    have nonone : ordCompl[5] u≠1 := by
      intro one
      have dec := Nat.ordProj_mul_ordCompl_eq_self u 5
      change 5^(u.factorization 5)*ordCompl[5] u=u at dec
      rw [one,mul_one] at dec
      have value : (s+1).factorization 5=u.factorization 5 := by
        rw [ue.1,Nat.factorization_mul (by decide) nz,Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2),zero_add]
      exact (Finset.mem_sdiff.mp g).2 (Finset.mem_filter.mpr ⟨sm,by rw [value,dec];exact ue.1⟩)
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd nonone
    have du := qd.trans (Nat.ordCompl_dvd u 5)
    have edge := du.trans (ue.1 ▸ dvd_mul_left u 2)
    have q2 : q≠2 := fun eq => ue.2 (eq ▸ du)
    have q5 : q≠5 := fun eq => Nat.not_dvd_ordCompl Nat.prime_five nz (eq ▸ qd)
    have q3 : q≠3 := fun eq => same (s3 3 Nat.prime_three (by decide) (by decide) s sm p pm (eq ▸ edge) (by omega))
    have skip : q∉({5}:Finset ℕ) := by simpa using q5
    have qm := s1 q qp q2 skip s sm edge
    have bin := fun hit => s4 q qp q2 skip hit s sm edge
    have red := (source_parity h hs pr pp pd qm q3 (fun same => bin (same ▸ pd))).1
    exact ⟨q,Finset.mem_filter.mpr ⟨qm,red,bin,fun hit => s8 q qp q2 skip (by simpa only [Nat.add_comm 1] using hit) s sm edge⟩,edge⟩
  let f (s : ℕ) := if hm : s∈G then (pick hm).choose else 0
  have spec (s : ℕ) (hm : s∈G) : f s∈outside n ∧ f s∣s+1 := by
    rw [show f s=(pick hm).choose from dif_pos hm]; exact (pick hm).choose_spec
  refine ⟨f,?_,spec⟩
  intro s sm u um eq
  have fm := (Finset.mem_filter.mp (spec u um).1).1
  have fst := (spec s sm).2
  rw [eq] at fst
  exact s3 _ (hP _ fm).1 (hP _ fm).2 (Finset.mem_filter.mp fm).2 s (parent sm) u (parent um) fst (spec u um).2

/-- The two starting values and their outside primes are disjoint. Three
consumes a further place among the simple primes. -/
theorem occupied_places {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    (bothSeeds n).card+(outside n).card+1≤(simple n).card := by
  classical
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,_,s4,_,_,s7,s8⟩ := facts hP (hK5 _) E
  obtain ⟨p,t,pp,pr,_,pd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have th := s1 3 Nat.prime_three (by decide) (by decide) p pm (by omega)
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have fD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have ep := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fD
  have sub : bothSeeds n ⊆ simple n := by
    intro s sm
    rcases Finset.mem_union.mp sm with b|a
    · obtain ⟨sp,dv,_⟩ := Nat.mem_primeFactors.mp b
      have ne : s≠2 := by rintro rfl; have := dvd_pow_self 2 mp.ne'; change 2∣2^(padicValNat 2 n)+1 at dv; omega
      have no5 : s≠5 := by
        rintro rfl
        obtain ⟨k,mk⟩ := four
        have z := (by decide : 2^4 ≡ 1 [MOD 5]).pow k
        change 5∣2^(padicValNat 2 n)+1 at dv
        rw [mk,pow_mul] at dv
        simp only [one_pow,Nat.ModEq] at z
        omega
      exact s2 _ sp ne (by simpa only [Finset.mem_singleton] using no5) dv
    · obtain ⟨ne,as⟩ := Finset.mem_erase.mp a
      obtain ⟨sp,dv,_⟩ := Nat.mem_primeFactors.mp as
      have no5 : s≠5 := by rintro rfl; have := dvd_pow_self 5 ep.ne'; omega
      exact s7 _ sp ne (by simpa only [Finset.mem_singleton] using no5) (by simpa only [Nat.add_comm 1] using dv)
  have disj : Disjoint (bothSeeds n) (outside n) := by
    apply Finset.disjoint_left.mpr
    intro s sm om
    obtain ⟨_,_,nb,nq⟩ := Finset.mem_filter.mp om
    rcases Finset.mem_union.mp sm with b|a
    · exact nb (Nat.dvd_of_mem_primeFactors b)
    · exact nq (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase a))
  have fresh : 3∉bothSeeds n ∪ outside n := by
    intro mem
    rcases Finset.mem_union.mp mem with a|b
    · rcases Finset.mem_union.mp a with b|a
      · exact s4 3 Nat.prime_three (by decide) (by decide) (Nat.dvd_of_mem_primeFactors b) p pm (by omega)
      · exact s8 3 Nat.prime_three (by decide) (by decide) (by
          simpa only [Nat.add_comm 1] using Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase a)) p pm (by omega)
    · have := (Finset.mem_filter.mp b).2.1; omega
  have inc : insert 3 (bothSeeds n ∪ outside n) ⊆ simple n := Finset.insert_subset th
    (Finset.union_subset sub (Finset.filter_subset ..))
  simpa only [Finset.card_insert_of_notMem fresh,Finset.card_union_of_disjoint disj] using Finset.card_le_card inc

/-- Every starting prime must ultimately be paid for either by an additional
power of two, or by a distinct simple prime whose successor is twice a power
of five. -/
theorem forest_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    (bothSeeds n).card+1≤(heavy n).card+(pureLeaves n).card ∧
    3*(bothSeeds n).card+2≤padicValNat 2 n+(exceptionalRoots (n.factorization 5)).card+(pureLeaves n).card := by
  classical
  let G := ((simple n \ heavy n) \ pureLeaves n)
  obtain ⟨f,inj,spec⟩ := all_light_matching h hs four
  have count : G.card≤(outside n).card := Finset.card_le_card_of_injOn f (fun s (sm : s∈G) => (spec s sm).1) inj
  have sub : simple n ⊆ G ∪ heavy n ∪ pureLeaves n := by
    intro s sm
    by_cases p : s∈pureLeaves n
    · exact Finset.mem_union_right _ p
    by_cases z : s∈heavy n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ z)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨sm,z⟩,p⟩))
  have cap := Finset.card_le_card sub
  have split1 := Finset.card_union_le (G ∪ heavy n) (pureLeaves n)
  have split2 := Finset.card_union_le G (heavy n)
  have space := occupied_places h hs four
  have cost := extra_two_cost h hs
  have earlier := (corrected_matching h hs four).2.1
  constructor <;> omega

end FermatSuccessor
