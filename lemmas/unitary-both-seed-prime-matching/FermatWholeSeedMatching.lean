import FermatFivePrimePeriod
import EvenFiveSourceBalance
import Mathlib.NumberTheory.Fermat

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def binary (n : ℕ) := (2^(padicValNat 2 n)+1).primeFactors

def outside (n : ℕ) := (simple n).filter (fun q => q%3=1 ∧
  ¬q∣2^(padicValNat 2 n)+1 ∧ ¬q∣5^(n.factorization 5)+1)

/-- Every prime in the binary seed has a smaller, distinct partner outside both seeds.
Three also belongs to the simple prime factors outside these two sets. -/
theorem whole_seed_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    (∃ f : ℕ → ℕ, Set.InjOn f (binary n) ∧ ∀ s∈binary n, f s∈outside n ∧ f s∣s+1 ∧ f s<s) ∧
    (binary n).card≤(outside n).card ∧ 2*(binary n).card+1≤(simple n).card := by
  classical
  let m := padicValNat 2 n
  let B := binary n
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,s4,_,_,_,s8⟩ := facts hP (hK5 _) E
  have base {s : ℕ} (mem : s∈B) : s∈simple n ∧ s%8=1 := by
    obtain ⟨sp,sd,_⟩ := Nat.mem_primeFactors.mp mem
    have oddPrime : s≠2 := by
      rintro rfl
      have even := dvd_pow_self 2 mp.ne'
      change 2∣2^(padicValNat 2 n)+1 at sd; omega
    obtain ⟨k,hk⟩ := four
    have seed : s∣(2^k)^(2^2)+1 := by
      change s∣2^(padicValNat 2 n)+1 at sd
      rw [hk,Nat.mul_comm 4 k,pow_mul] at sd
      exact sd
    obtain ⟨j,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt sp oddPrime seed
    change s=j*8+1 at eq
    have := sp.two_le
    exact ⟨s2 s sp (by omega) (by simp only [Finset.mem_singleton]; omega) sd,by omega⟩
  obtain ⟨p,t,pp,pr,pd,pseed,_,tp,tr,te,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pseed
  have tm := s1 3 Nat.prime_three (by decide) (by decide) p pm (by omega)
  have pick {s : ℕ} (sm : s∈B) : ∃ q∈outside n, q∣s+1 := by
    obtain ⟨parent,s8res⟩ := base sm
    have advance {q : ℕ} (qp : q.Prime) (q2 : q≠2) (q3 : q≠3) (q5 : q≠5) (edge : q∣s+1) :
        q∈outside n := by
      have skip : q∉({5}:Finset ℕ) := by simpa using q5
      have qm := s1 q qp q2 skip s parent edge
      have bin := fun hit => s4 q qp q2 skip hit s parent edge
      have red := (source_parity h hs pr pp pseed qm q3 (fun same => bin (same ▸ pseed))).1
      exact Finset.mem_filter.mpr ⟨qm,red,bin,fun hit => s8 q qp q2 skip (by simpa only [Nat.add_comm 1] using hit) s parent edge⟩
    by_cases same : s=p
    · subst s
      have edge := (dvd_mul_left t 6).trans te
      exact ⟨t,advance tp (by omega) (by omega) (by omega) edge,edge⟩
    let u := (s+1)/2
    have ue : s+1=2*u ∧ ¬2∣u := by dsimp [u]; omega
    have pos : u≠0 := by omega
    have nonone : ordCompl[5] u≠1 := by
      intro one
      have de := Nat.ordProj_mul_ordCompl_eq_self u 5
      change 5^(u.factorization 5)*ordCompl[5] u=u at de
      rw [one,mul_one] at de
      exact no_pure_binary (hP s parent).1 (by rw [de]; exact ue.1) four (Nat.dvd_of_mem_primeFactors sm)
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
  have disj : Disjoint B (outside n) := Finset.disjoint_left.mpr (fun s bs os =>
    (Finset.mem_filter.mp os).2.2.1 (Nat.dvd_of_mem_primeFactors bs))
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

#print axioms whole_seed_matching
end FermatSuccessor
