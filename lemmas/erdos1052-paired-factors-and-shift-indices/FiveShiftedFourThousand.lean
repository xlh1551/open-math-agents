import FiveShiftedLocalAll
import FiveShiftedCatalogueAll
import FiveWagstaffSmallComplete
namespace FiveSuccessorTransfer
open FiveNoFive FiveSuccessorPool FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
private def classified (k : ℕ) : Bool :=
  let s := 6*k+1
  decide (s<1987 ∨ 4000≤s ∨ s=3469 ∨ s=3931) || localExcludedTable.contains s || catalogueExcludedTable.contains s ||
    (List.range 65).any (fun t => decide (1<t ∧ t<s ∧ t∣s))

theorem shifted_small_complete {n p s : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (sp : s.Prime) (div : s∣(p-2)/5)
    (cap : s<4000) : s=3469 ∨ s=3931 := by
  have low := shifted_prime_floor D pp pa pr sp div
  obtain ⟨om,_,res,no5,cause⟩ := prime_shift_profile D pp pa pr
  let u := (p-2)/5
  have od : Odd u := Nat.odd_iff.mpr (by change u%6=1 at res;omega)
  have rs := divisor_residue D om (od.of_dvd_nat div) (fun h => (by change u%6=1 at res;omega : ¬3∣u) (h.trans div))
    (fun h => no5 (h.trans div)) ((OddFiveSeeds.odd_divisor_seed (b:=2) od div).trans cause)
  have table : (List.range 667).all classified=true := by decide +kernel
  have row := List.all_eq_true.mp table (s/6) (List.mem_range.mpr (by omega))
  have eq : 6*(s/6)+1=s := by omega
  simp only [classified,eq,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at row
  rcases row with ((a|l)|r)|composite
  · omega
  · exact (localExcludedTable_spec s l D pp pa pr div).elim
  · exact (catalogueExcludedTable_spec s r D pp pa pr div).elim
  · obtain ⟨t,_,test⟩ := List.any_eq_true.mp composite
    obtain ⟨lo,hi,dvd⟩ := of_decide_eq_true test
    rcases (Nat.dvd_prime sp).mp dvd with h|h <;> omega

theorem shifted_floor_3469 {n p s : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) (sp : s.Prime) (div : s∣(p-2)/5) : 3469≤s := by
  by_contra! below
  rcases shifted_small_complete D pp pa pr sp div (by omega) with h|h <;> omega

/-- A composite normalized shift cannot occur below the square of its least possible prime divisor. -/
theorem prime_or_large_shift {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (pr : (block p).Prime) :
    p=7 ∨ (((p-2)/5).Prime ∧ 4000≤(p-2)/5) ∨ 60169807≤p := by
  by_cases small : p≤20000
  · exact Or.inl (small_wagstaff_index D pp pa pr small)
  right
  let u := (p-2)/5
  have shape := (prime_shift_profile D pp pa pr).2.1
  change p-2=5*u at shape
  by_cases prime : u.Prime
  · exact Or.inl ⟨prime,by change 4000≤u; omega⟩
  right
  have least := shifted_floor_3469 D pp pa pr (Nat.minFac_prime (by dsimp [u];omega : u≠1)) (Nat.minFac_dvd u)
  have square := Nat.minFac_sq_le_self (by dsimp [u];omega : 0<u) prime
  have lo := Nat.pow_le_pow_left least 2
  norm_num1 at lo
  omega
end FiveSuccessorTransfer
#print axioms FiveSuccessorTransfer.shifted_small_complete
#print axioms FiveSuccessorTransfer.shifted_floor_3469
#print axioms FiveSuccessorTransfer.prime_or_large_shift
