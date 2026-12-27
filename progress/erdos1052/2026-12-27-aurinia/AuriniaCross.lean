import AuriniaShell

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

theorem aur_four {i t : ℕ} (mod8 : r%8=3) (odd : Odd t) (eq : r+1=2^i*t) : i=2 := by
  by_cases lo : i<2
  · obtain ⟨m,hm⟩ := odd
    rcases (show i=0 ∨ i=1 by omega) with e|e <;> rw [e] at eq <;> norm_num at eq <;> omega
  by_cases hi : 3 ≤ i
  · have dv : 8∣r+1 := by
      rw [eq]
      exact dvd_mul_of_dvd_left (show 2^3∣2^i from pow_dvd_pow 2 hi) _
    omega
  omega

theorem aur_cross (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (inside : r∈aubSmall T (b+1)) :
    ∃ L : Finset ℕ, L⊆A ∧ r+1=4*z*(∏ q∈L,q) ∧ 2^b≤r ∧ r<2^(b+1) := by
  let j := (b+1)*(aubSmall T (b+1)).card
  have cap : shiftProduct (aubSmall T (b+1))∣
      2^j*(aubOdd S T*(∏ q∈aubSmall T (b+1),q)) := aub_capacity C.cand (b+1)
  rw [C.price] at cap
  have cut := aur_cut C st z j cap
  have rm : r∈aurShell T b := mem_sdiff.mpr ⟨inside,st.outside⟩
  have sd : r+1∣shiftProduct (aurShell T b) := dvd_prod_of_mem (fun q : ℕ => q+1) rm
  have hit := sd.trans cut
  obtain ⟨v,eq⟩ := C.paid
  obtain ⟨zp,z2⟩ := aur_member C C.zm
  have pos : 0<z*v := eq ▸ Nat.succ_pos r
  rw [eq,mul_left_comm] at hit
  obtain ⟨i,L,sub,price⟩ := aur_extract st.spec (Nat.pos_of_mul_pos_left pos)
    (Nat.dvd_of_mul_dvd_mul_left zp.pos hit)
  have no : ¬2∣(∏ q∈L,q) := by
    intro dv
    obtain ⟨q,qm,qd⟩ := Nat.prime_two.prime.exists_mem_finset_dvd dv
    obtain ⟨qp,q2⟩ := st.spec q (sub qm)
    exact q2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qp).mp qd).symm
  have odd : Odd (∏ q∈L,q) := Nat.odd_iff.mpr (by omega)
  have sum : r+1=2^i*(z*(∏ q∈L,q)) := by rw [eq,price,mul_left_comm]
  have four := aur_four C.mod8 ((zp.odd_of_ne_two z2).mul odd) sum
  refine ⟨L,sub,?_,(aur_shell_mem.mp rm).2⟩
  rw [sum,four,←mul_assoc,show (2:ℕ)^2=4 by decide]

#print axioms aur_four
#print axioms aur_cross

end FiveSeedForest
