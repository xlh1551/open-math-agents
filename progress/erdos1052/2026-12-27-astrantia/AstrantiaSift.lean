import AstrantiaTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {q : ℕ} {U D P : Finset ℕ}

def astSmall (U : Finset ℕ) := U.filter fun q => q<512

theorem ast_small_left (free : AstFree U) (m : q∈astSmall U) :
    q+1∣512*(∏ r∈astSmall U,r) := by
  obtain ⟨qm,lt⟩ := mem_filter.mp m
  apply ast_extract (k:=9) free (filter_subset _ _)
    (dvd_prod_of_mem (fun i : ℕ => i+1) qm) _ (Nat.succ_pos _) (by omega)
  intro r rm dv
  obtain ⟨rb,rp,_⟩ := free.spec r rm
  obtain ⟨qb,qp,_⟩ := free.spec q qm
  exact mem_filter.mpr ⟨rm,(asc_step qp (by omega) rp (by omega) dv).trans lt⟩

def astTrim (P : Finset ℕ) := P.filter fun q => q+1∣512*(∏ r∈P,r)

theorem ast_trim (free : AstFree U) (sub : astSmall U⊆P) : astSmall U⊆astTrim P := by
  intro q m
  have step := prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) sub
  exact mem_filter.mpr ⟨sub m,(ast_small_left free m).trans (Nat.mul_dvd_mul_left _ step)⟩

def astFirst : Finset ℕ :=
  {7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,
   211,223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,
   439,457,463,487,499}

def astSecond : Finset ℕ :=
  {7,13,31,37,61,73,103,127,151,157,181,193,223,277,313,397,421,433,457,487}

def astThird : Finset ℕ := {7,13,31,61,73,103,127,181,223,313,433,487}

def astFinal : Finset ℕ := {7,13,31,61,103,127,181,223,433,487}

theorem ast_sift (free : AstFree U) : astSmall U⊆astFinal := by
  have start : astSmall U⊆astFirst := by
    have tab : ∀ q∈range 512,q%3=1 → 7≤q → q.Prime → q∈astFirst := by decide +kernel
    intro q m
    obtain ⟨qm,lt⟩ := mem_filter.mp m
    obtain ⟨qb,qp,res⟩ := free.spec q qm
    exact tab _ (mem_range.mpr lt) res qb qp
  have a : astTrim astFirst⊆astSecond := by decide +kernel
  have b : astTrim astSecond⊆astThird := by decide +kernel
  have c : astTrim astThird⊆astFinal := by decide +kernel
  have one := (ast_trim free start).trans a
  have two := (ast_trim free one).trans b
  exact (ast_trim free two).trans c

theorem ast_small_div (free : AstFree U) :
    shiftProduct (astSmall U)∣2^90*(∏ r∈astSmall U,r) := by
  let V := astSmall U
  have sub : V⊆U := filter_subset _ _
  have div : shiftProduct V∣shiftProduct U :=
    prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) sub
  have size : V.card≤10 := (card_le_card (ast_sift free)).trans (by decide +kernel)
  have bound : shiftProduct V≤2^90 := calc
    _ ≤ ∏ _q∈V,(2:ℕ)^9 :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun q m => by have := (mem_filter.mp m).2;omega)
    _ = 2^(9*V.card) := by rw [prod_const,pow_mul]
    _ ≤ 2^90 := Nat.pow_le_pow_right (by decide) (by omega)
  apply ast_extract free sub div _ (prod_pos fun _ _ => Nat.succ_pos _) bound
  intro q qm hit
  obtain ⟨qb,qp,_⟩ := free.spec q qm
  obtain ⟨r,rm,rd⟩ := qp.prime.exists_mem_finset_dvd (show q∣∏ i∈V,(i+1) from hit)
  obtain ⟨rb,rp,_⟩ := free.spec r (sub rm)
  exact mem_filter.mpr ⟨qm,(asc_step rp (by omega) qp (by omega) rd).trans (mem_filter.mp rm).2⟩

#print axioms ast_small_left
#print axioms ast_trim
#print axioms ast_sift
#print axioms ast_small_div

end FiveSeedForest
