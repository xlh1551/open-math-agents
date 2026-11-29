import FermatForestLeaves

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- The excess of the triple initial-prime count above the two-exponent and
the exact seed exceptions has an explicit five-exponent cost. -/
theorem triple_count_deficit {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    let d := 3*(bothSeeds n).card+2-padicValNat 2 n-(exceptionalRoots (n.factorization 5)).card
    3*(d*(d+1))≤2*n.factorization 5 := by
  let d := 3*(bothSeeds n).card+2-padicValNat 2 n-(exceptionalRoots (n.factorization 5)).card
  have room := (forest_budget h hs four).2
  have le : d≤(pureLeaves n).card := by dsimp [d];omega
  exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul le (Nat.succ_le_succ le))).trans (pure_leaf_budget h hs four)

private theorem extra_at_one_prime {n q k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (qm : q∈heavy n)
    (vk : 2+k≤(q+1).factorization 2) :
    (simple n).card+(heavy n).card+k≤padicValNat 2 n := by
  classical
  have inc := (Finset.mem_filter.mp qm).1
  have rem := (Finset.mem_filter.mp qm).2
  let w (p : ℕ) := 1+(if p%4=3 then 1 else 0)
  have pt (p : ℕ) (mem : p∈simple n) : w p≤(p+1).factorization 2 := by
    have odd := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp mem).1)).odd_of_ne_two (Finset.mem_erase.mp (Finset.mem_filter.mp mem).1).1
    have eo := Nat.odd_iff.mp odd
    dsimp [w]
    split_ifs with rr
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by change 4∣p+1; omega)
    · exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
  have small := Finset.sum_le_sum (s:=(simple n).erase q) (fun p pm => pt p (Finset.mem_of_mem_erase pm))
  have sw := Finset.sum_erase_add (simple n) w inc
  have sv := Finset.sum_erase_add (simple n) (fun p => (p+1).factorization 2) inc
  rw [two_accounting h hs] at sv
  have we : w q=2 := by simp [w,rem]
  have sm : (∑ p∈simple n,w p)=(simple n).card+(heavy n).card := by simp [w,heavy,Finset.sum_add_distrib]
  rw [we,sm] at sw
  omega

/-- At five-exponent two or four there are no simple light pure-five leaves
anywhere. The chain from the five-seed supplies additional powers of two. -/
theorem small_forest_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (small : n.factorization 5=2 ∨ n.factorization 5=4) :
    pureLeaves n=∅ ∧ 3*(bothSeeds n).card+2+(n.factorization 5)/2≤padicValNat 2 n := by
  let e := n.factorization 5
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP (hK5 _) E
  have choice : ∃ q∈heavy n, 2+e/2≤(q+1).factorization 2 ∧
      (e=4 → (q+1).factorization 5=1) := by
    rcases small with e2|e4
    · have seed : 13∣1+5^n.factorization 5 := by rw [e2];decide
      have root := s7 _ (by decide : Nat.Prime 13) (by decide) (by decide) seed
      have child := s1 _ (by decide : Nat.Prime 7) (by decide) (by decide) _ root (by decide)
      refine ⟨7,Finset.mem_filter.mpr ⟨child,by decide⟩,?_,?_⟩
      · change 2+n.factorization 5/2≤_; rw [e2]
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 7+1≠0)).mp (by decide)
      · intro bad;change n.factorization 5=4 at bad;omega
    · have seed : 313∣1+5^n.factorization 5 := by rw [e4];decide
      have root := s7 _ (by norm_num : Nat.Prime 313) (by decide) (by decide) seed
      have child := s1 _ (by norm_num : Nat.Prime 157) (by decide) (by decide) _ root (by decide)
      have last := s1 _ (by decide : Nat.Prime 79) (by decide) (by decide) _ child (by decide)
      refine ⟨79,Finset.mem_filter.mpr ⟨last,by decide⟩,?_,?_⟩
      · change 2+n.factorization 5/2≤_;rw [e4]
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 79+1≠0)).mp (by decide)
      · intro
        change (16*5:ℕ).factorization 5=1
        rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣16),Nat.prime_five.factorization_self]
  obtain ⟨q,qm,extra,weight⟩ := choice
  have empty : pureLeaves n=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p pm
    let w (s : ℕ) := (s+1).factorization 5
    have sm : p∈simple n := (Finset.mem_filter.mp pm).1
    have pure : p+1=2*5^(w p) := (Finset.mem_filter.mp pm).2
    have bound := (pure_weight_residue (hP p sm).1 pure).1
    have total : (∑ s∈simple n,w s)=e := five_accounting h hs four
    have same := Finset.single_le_sum (f:=w) (fun i _ => Nat.zero_le _) sm
    rw [total] at same
    rcases small with e2|e4
    · change e=2 at e2;omega
    · change e=4 at e4
      have qw : w q=1 := weight e4
      have ne : p≠q := by intro eq;rw [eq,qw] at bound;omega
      have pair : ({p,q}:Finset ℕ) ⊆ simple n := Finset.insert_subset sm (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp qm).1)
      have limit := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) pair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair ne,total,qw] at limit
      omega
  have absent : exceptionalRoots e=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p pm
    obtain ⟨sp,dv,a,eq⟩ := exceptional_iff.mp pm
    have cost := (exception_quadratic sp eq dv).2
    have low := (pure_weight_residue sp eq).1
    have sq := Nat.mul_self_le_mul_self low
    have low_e : e≤4 := by dsimp [e];omega
    nlinarith only [cost,sq,low_e]
  have first := (corrected_matching h hs four).2.1
  change (bothSeeds n).card≤(outside n).card+(exceptionalRoots e).card at first
  rw [absent,Finset.card_empty,Nat.add_zero] at first
  have next := (forest_budget h hs four).1
  rw [empty,Finset.card_empty,Nat.add_zero] at next
  have room := occupied_places h hs four
  have c2 := extra_at_one_prime h hs qm extra
  refine ⟨empty,?_⟩
  change 3*(bothSeeds n).card+2+e/2≤padicValNat 2 n
  omega

end FermatSuccessor
