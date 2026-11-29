import FourEightUnrestrictedCount
import EvenFiveFullOrders
namespace FourEightSupplier
open EvenFiveSource EvenFiveOrders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def binaryRoots (n : ℕ) := (2^(padicValNat 2 n)+1).primeFactors.erase 5

theorem weighted_joint_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    (oddSeedFactors n).card+(binaryRoots n).card+((binaryRoots n).filter (fun p => p%8=3)).card+5 ≤ padicValNat 2 n := by
  classical
  let m := padicValNat 2 n
  let A := oddSeedFactors n
  let B := binaryRoots n
  let S := simple n
  let w (q : ℕ) := (q+1).factorization 2
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨edge,broot,_,bsep,_,_,_,_⟩ := facts hp (hK5 _) E
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have b2 : ¬2∣2^m+1 := by have := dvd_pow_self 2 (show m≠0 by exact mp.ne');omega
  have fromA {p : ℕ} (pd : p∈A) : p%24=1 ∧ p∈S := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp pd
    obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp mem
    exact twenty_four h hs four pp ne div
  have fromB {p : ℕ} (pd : p∈B) : p.Prime ∧ p≠2 ∧ p≠5 ∧ p∣2^m+1 ∧ p∈S := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp pd
    obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp mem
    have diff : p≠2 := by rintro rfl; exact b2 div
    exact ⟨pp,diff,ne,div,broot p pp diff (by simpa using ne) div⟩
  have p313 := (twenty_four h hs four (by norm_num : Nat.Prime 313) (by decide)
    ((by decide : 313∣1+5^4).trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) four))).2
  have p157 : 157∈S := edge 157 (by norm_num) (by decide) (by decide) 313 p313 (by decide)
  have p79 : 79∈S := edge 79 (by norm_num) (by decide) (by decide) 157 p157 (by decide)
  have noB {p u : ℕ} (bp : p∈B) (um : u∈S) (du : p∣u+1) : False := by
    obtain ⟨pp,p2,p5,di,_⟩ := fromB bp
    exact bsep p pp p2 (by simpa using p5) di u um du
  have no157 : 157∉A∪B := by
    intro z
    rcases Finset.mem_union.mp z with a|b
    · exact (by decide : 157%24≠1) (fromA a).1
    · exact noB b p313 (by decide)
  have no79 : 79∉insert 157 (A∪B) := by
    intro z
    rcases Finset.mem_insert.mp z with ns|mem
    · contradiction
    rcases Finset.mem_union.mp mem with a|b
    · exact (by decide : 79%24≠1) (fromA a).1
    · exact noB b p157 (by decide)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ap bp
    obtain ⟨pp,p2,p5,db,_⟩ := fromB bp
    have da := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp ap).2).2.1
    have sq := Nat.mul_dvd_mul db da
    have dv := (sq.mul_right (∏s∈S,(s+1)))
    exact S_sq hp (hK5 _) E pp p2 (by simpa using p5) dv
  have sub : insert 79 (insert 157 (A∪B))⊆S := Finset.insert_subset p79 (Finset.insert_subset p157
    (Finset.union_subset (fun p pm => (fromA pm).2) fun p pm => (fromB pm).2.2.2.2))
  have cap := (Finset.sum_le_sum_of_subset sub (f:=w)).trans (simple_two_budget h hs)
  rw [Finset.sum_insert no79,Finset.sum_insert no157] at cap
  have cost (p : ℕ) (pm : p∈A∪B) : 1≤w p := by
    have sm := sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pm))
    have po := (hp p sm).1.odd_of_ne_two (hp p sm).2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by simpa using even_iff_two_dvd.mp po.add_one)
  rw [Finset.sum_union dis] at cap
  have countA := Finset.sum_le_sum (s:=A) (fun p pm => cost p (Finset.mem_union_left B pm))
  have countB := Finset.sum_le_sum (s:=B) (f:=fun p => 1+(if p%8=3 then 1 else 0)) (g:=w) (by
    intro p pm
    split_ifs with residue
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (Nat.succ_ne_zero p)).mp (by
        change 4∣p+1
        omega)
    · exact cost p (Finset.mem_union_right A pm))
  rw [Finset.sum_add_distrib,←Finset.card_filter] at countB
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at countA countB
  have h79 : 4≤w 79 := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=79+1) (Nat.succ_ne_zero _)).mp (by decide)
  have h157 : 1≤w 157 := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=157+1) (Nat.succ_ne_zero _)).mp (by decide)
  change A.card+B.card+(B.filter (fun p => p%8=3)).card+5≤_
  omega

theorem joint_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    (oddSeedFactors n).card+(binaryRoots n).card+5 ≤ padicValNat 2 n := by
  have := weighted_joint_support h hs four
  omega

theorem joint_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    recurringCount n+(binaryRoots n).card+5≤padicValNat 2 n := by
  have x := full_count h hs four
  have y := joint_support h hs four
  omega
end FourEightSupplier
