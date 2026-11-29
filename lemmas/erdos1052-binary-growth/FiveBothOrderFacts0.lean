import FiveBothOrdersBase
namespace FiveBothOrders
open FiveNoFive FiveSparseKeys
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
theorem ord3 : orderOf (-2:ZMod 3)=1 := by
  apply exact_prime_list [] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
theorem admit3 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 3∣2^(padicValNat 2 n)+1) : ∃d,(d,3)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord3] at oh
  exact ⟨1,by decide +kernel,oh⟩
theorem ord43 : orderOf (-2:ZMod 43)=7 := by
  apply exact_prime_list [7] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit43 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 43∣2^(padicValNat 2 n)+1) : ∃d,(d,43)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord43] at oh
  exact ⟨7,by decide +kernel,oh⟩
theorem ord11923 : orderOf (-2:ZMod 11923)=1987 := by
  apply exact_prime_list [1987] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit11923 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 11923∣2^(padicValNat 2 n)+1) : ∃d,(d,11923)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord11923] at oh
  exact ⟨1987,by decide +kernel,oh⟩
theorem ord19843 : orderOf (-2:ZMod 19843)=3307 := by
  apply exact_prime_list [3307] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit19843 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 19843∣2^(padicValNat 2 n)+1) : ∃d,(d,19843)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord19843] at oh
  exact ⟨3307,by decide +kernel,oh⟩
theorem ord21283 : orderOf (-2:ZMod 21283)=3547 := by
  apply exact_prime_list [3547] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit21283 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 21283∣2^(padicValNat 2 n)+1) : ∃d,(d,21283)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord21283] at oh
  exact ⟨3547,by decide +kernel,oh⟩
theorem ord97378243 : orderOf (-2:ZMod 97378243)=4507 := by
  apply exact_prime_list [4507] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit97378243 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 97378243∣2^(padicValNat 2 n)+1) : ∃d,(d,97378243)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord97378243] at oh
  exact ⟨4507,by decide +kernel,oh⟩
theorem ord11805067 : orderOf (-2:ZMod 11805067)=7207 := by
  apply exact_prime_list [7207] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit11805067 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 11805067∣2^(padicValNat 2 n)+1) : ∃d,(d,11805067)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord11805067] at oh
  exact ⟨7207,by decide +kernel,oh⟩
theorem ord227467 : orderOf (-2:ZMod 227467)=12637 := by
  apply exact_prime_list [12637] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit227467 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 227467∣2^(padicValNat 2 n)+1) : ∃d,(d,227467)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord227467] at oh
  exact ⟨12637,by decide +kernel,oh⟩
theorem ord688657 : orderOf (-2:ZMod 688657)=14347 := by
  apply exact_prime_list [14347] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit688657 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 688657∣2^(padicValNat 2 n)+1) : ∃d,(d,688657)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord688657] at oh
  exact ⟨14347,by decide +kernel,oh⟩
theorem ord688115257 : orderOf (-2:ZMod 688115257)=15473 := by
  apply exact_prime_list [15473] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit688115257 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 688115257∣2^(padicValNat 2 n)+1) : ∃d,(d,688115257)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord688115257] at oh
  have bad := index_one_mod_six D (by norm_num1 : Nat.Prime 15473) ((by decide : 15473∣15473).trans oh)
  norm_num at bad
theorem ord545731 : orderOf (-2:ZMod 545731)=18191 := by
  apply exact_prime_list [18191] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit545731 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 545731∣2^(padicValNat 2 n)+1) : ∃d,(d,545731)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord545731] at oh
  have bad := index_one_mod_six D (by norm_num1 : Nat.Prime 18191) ((by decide : 18191∣18191).trans oh)
  norm_num at bad
theorem ord438937 : orderOf (-2:ZMod 438937)=18289 := by
  apply exact_prime_list [18289] (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro p pm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl <;> norm_num1
theorem admit438937 {n : ℕ} {S : Finset ℕ} (D : Data n S) (hit : 438937∣2^(padicValNat 2 n)+1) : ∃d,(d,438937)∈allowed ∧ d∣padicValNat 2 n := by
  have res := D.residue
  have oh := index_order (Nat.odd_iff.mpr (by omega)) hit
  rw [ord438937] at oh
  exact ⟨18289,by decide +kernel,oh⟩
end FiveBothOrders
