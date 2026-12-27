import CallunaMarks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n d t f a b r F G k L : ℕ} {S T W V : Finset ℕ}

theorem cln_leaf (D : Data n S) (m : r∈arn_terminals (forest (ordinary n S) F)) :
    r+1=2^((r+1).factorization 2)*(∏ s∈S,s^((r+1).factorization s)) := by
  obtain ⟨rm,no⟩ := mem_filter.mp m
  have ro := (mem_filter.mp rm).1
  obtain ⟨pm,r2,rs⟩ := mem_filter.mp ro
  have rp := Nat.prime_of_mem_primeFactors pm
  have supp : (r+1).primeFactors⊆insert 2 S := by
    intro u um
    obtain ⟨up,ud,_⟩ := Nat.mem_primeFactors.mp um
    by_contra out
    obtain ⟨u2,us⟩ := not_or.mp (fun h => out (mem_insert.mpr h))
    have un := ordinary_successor D rp r2 rs (Nat.dvd_of_mem_primeFactors pm) up u2 ud
    have uo : u∈ordinary n S :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨up,un,D.perfect.2.ne'⟩,u2,us⟩
    obtain ⟨_,x,xm,xd,path⟩ := mem_filter.mp rm
    exact no u (mem_filter.mpr ⟨uo,x,xm,xd,path.tail ⟨ro,uo,ud⟩⟩) ud
  have no2 : 2∉S := fun h => ((D.repeated 2).mp h).2.1 rfl
  calc
    r+1 = ∏ p∈(r+1).primeFactors,p^((r+1).factorization p) :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)
    _ = ∏ p∈insert 2 S,p^((r+1).factorization p) := by
      apply prod_subset supp
      intro p _ out
      have v : (r+1).factorization p=0 := by
        by_contra h
        exact out (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using h)
      rw [v,pow_zero]
    _ = _ := prod_insert no2

theorem cln_single {s : ℕ} (r : ℕ) (sm : s∈S) :
    (r+1).factorization s≤oddCost S {r} := by
  rw [←singleton_charge]
  exact single_le_sum (f:=charge {r}) (fun _ _ => Nat.zero_le _) sm

theorem cln_small (D : Data n S) (m : r∈arn_terminals (forest (ordinary n S) F))
    (cheap : oddCost S (forest (ordinary n S) F)<d) (lt : r<2^(cltCut d)) :
    r∈clnMarks d S := by
  have le := arn_cost_mono S (singleton_subset_iff.mpr (mem_filter.mp m).1)
  have eq := cln_leaf D m
  have pos : 0<∏ s∈S,s^((r+1).factorization s) :=
    prod_pos fun s sm => pow_pos ((D.repeated s).mp sm).1.pos _
  have cut : 2^((r+1).factorization 2)≤2^(cltCut d) := by
    apply (Nat.le_mul_of_pos_right _ pos).trans
    rw [←eq]
    omega
  exact cln_mem D.shape (r+1).factorization
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cut)
    (fun _ sm => ((cln_single r sm).trans le).trans_lt cheap) eq

theorem cln_mersenne (D : Data n S) (m : r∈arn_terminals (forest (ordinary n S) F))
    (no : ¬3∣F) (free : oddCost S {r}=0) (high : 2^b≤r) :
    ∃ v : ℕ,b<v ∧ Odd v ∧ r+1=2^v := by
  let v := (r+1).factorization 2
  have form := cln_leaf D m
  have one : (∏ s∈S,s^((r+1).factorization s))=1 := by
    apply prod_eq_one
    intro s sm
    rw [Nat.eq_zero_of_le_zero ((cln_single r sm).trans_eq free),pow_zero]
  rw [one,mul_one] at form
  change r+1=2^v at form
  have rm := (mem_filter.mp m).1
  have ne : r≠3 := fun h => arn_no_three D no (h ▸ rm)
  have odd : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra h
    have even : v=2*(v/2) := by omega
    have same := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
    rw [←pow_mul,←even,one_pow,←form] at same
    change (r+1)%3=1 at same
    have := ordinary_mod_three D (mem_filter.mp rm).1 ne
    omega
  exact ⟨v,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega),odd,form⟩

#print axioms cln_leaf
#print axioms cln_single
#print axioms cln_small
#print axioms cln_mersenne

end FiveSeedForest
