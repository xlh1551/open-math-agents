import AuriniaKeep
import AuriniaExtract

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z w d k b : ℕ} {S T A : Finset ℕ}

def aurShell (T : Finset ℕ) (b : ℕ) : Finset ℕ := aubSmall T (b+1) \ aubSmall T b

theorem aur_nested (T : Finset ℕ) (b : ℕ) : aubSmall T b⊆aubSmall T (b+1) := by
  intro q qm
  obtain ⟨h,lt⟩ := mem_filter.mp qm
  refine mem_filter.mpr ⟨h,?_⟩
  rw [pow_succ]
  omega

theorem aur_shell_mem {q : ℕ} : q∈aurShell T b ↔ q∈T ∧ 2^b≤q ∧ q<2^(b+1) := by
  simp only [aurShell,aubSmall,mem_sdiff,mem_filter]
  exact ⟨fun ⟨⟨h,hi⟩,out⟩ => ⟨h,le_of_not_gt (fun l => out ⟨h,l⟩),hi⟩,
    fun ⟨h,lo,hi⟩ => ⟨⟨h,hi⟩,fun m => lo.not_gt m.2⟩⟩

-- An edge from q to v uses at least 2*q in v+1, so no shell can
-- contain both ends. This allows the new ordinary factors to cancel.
theorem aur_shell_coprime (C : AurContext p S T r z w d) (b : ℕ) :
    Nat.Coprime (shiftProduct (aurShell T b)) (∏ q∈aurShell T b,q) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q h
  obtain ⟨qm,lo,_⟩ := aur_shell_mem.mp h
  obtain ⟨qb,qp,_⟩ := aub_spec C.cand qm
  apply Nat.Coprime.symm
  apply qp.coprime_iff_not_dvd.mpr
  intro dv
  obtain ⟨v,vm,vd⟩ :=
    qp.prime.exists_mem_finset_dvd (show q∣∏ i∈aurShell T b,(i+1) from dv)
  obtain ⟨vt,_,hi⟩ := aur_shell_mem.mp vm
  obtain ⟨vb,vp,_⟩ := aub_spec C.cand vt
  have hit := (Nat.coprime_two_left.mpr (qp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (vp.odd_of_ne_two (by omega)).add_one) vd
  have le := Nat.le_of_dvd (Nat.succ_pos v) hit
  rw [pow_succ] at hi
  have eq : q=2^b := by omega
  have two := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    (qp.dvd_of_dvd_pow (show q∣2^b by rw [eq]))
  omega

theorem aur_cut (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (u j : ℕ) (dv : shiftProduct (aubSmall T (b+1))∣
      2^j*((u*w)*(∏ q∈aubSmall T (b+1),q))) :
    shiftProduct (aurShell T b)∣2^(j+d)*(u*(∏ q∈A,q)) := by
  let X := aurShell T b
  let D := aubSmall T b
  have pos : 0<shiftProduct D := prod_pos fun _ _ => Nat.succ_pos _
  have split : shiftProduct (aubSmall T (b+1))=shiftProduct X*shiftProduct D :=
    (prod_sdiff (f:=fun q : ℕ => q+1) (aur_nested T b)).symm
  have whole : (∏ q∈aubSmall T (b+1),q)=(∏ q∈X,q)*(∏ q∈D,q) :=
    (prod_sdiff (aur_nested T b)).symm
  rw [split,whole] at dv
  apply (aur_shell_coprime C b).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left pos
  change shiftProduct D*shiftProduct X∣
    shiftProduct D*((2^(j+d)*(u*(∏ q∈A,q)))*(∏ q∈X,q))
  have eq : 2^k*w*(∏ q∈D,q)=2^d*(∏ q∈A,q)*shiftProduct D := st.eq
  calc
    shiftProduct D*shiftProduct X = shiftProduct X*shiftProduct D := mul_comm _ _
    _ ∣ 2^j*((u*w)*((∏ q∈X,q)*(∏ q∈D,q))) := dv
    _ ∣ 2^k*(2^j*((u*w)*((∏ q∈X,q)*(∏ q∈D,q)))) := dvd_mul_left _ _
    _ = (2^j*(u*(∏ q∈X,q)))*(2^k*w*(∏ q∈D,q)) := by ring
    _ = _ := by rw [eq,pow_add];ring

#print axioms aur_nested
#print axioms aur_shell_mem
#print axioms aur_shell_coprime
#print axioms aur_cut

end FiveSeedForest
