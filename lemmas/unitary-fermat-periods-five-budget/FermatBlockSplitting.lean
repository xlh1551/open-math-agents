import FermatPrimePowerIndices

namespace FermatSquarefree
open Polynomial

private def residues (k : ℕ) (allThree : Bool) : ZMod 5 × ZMod 5 :=
  if allThree then
    match k with
    | 0 => (3,4)
    | 1 => (3,2)
    | 2 => (4,4)
    | _ => (1,1)
  else (1,1)

private theorem residue_step (k : ℕ) (a t : Bool) (x y : ZMod 5)
    (hx : x*(residues k a).1 = if t then (residues k a).2 else (residues k a).1)
    (hy : y*(residues k a).2 = if t then (residues k a).1 else (residues k a).2) :
    (x,y) = residues (k+1) (t && a) := by
  revert x y
  match k with
  | 0 | 1 | 2 | k+3 => cases a <;> cases t <;> simp only [residues, Bool.false_and,Bool.true_and] <;> decide

private theorem step_mod_five {a p : ℕ} (hp : p.Prime) (nd : ¬p∣2*a) (v : ZMod 5) :
    (cyclotomic (2*(p*a)) (ZMod 5)).eval v * (cyclotomic (2*a) (ZMod 5)).eval v =
      (cyclotomic (2*a) (ZMod 5)).eval (v^p) := by
  have eq := congrArg (fun f : (ZMod 5)[X] => f.eval v)
    (cyclotomic_expand_eq_cyclotomic_mul hp nd (ZMod 5))
  rw [show 2*(p*a)=2*a*p by ring]
  simpa only [expand_eval,eval_mul] using eq.symm

private theorem block_residues {d : ℕ} (od : Odd d) (sf : Squarefree d) :
    ((cyclotomic (2*d) (ZMod 5)).eval 2, (cyclotomic (2*d) (ZMod 5)).eval 3) =
    residues d.primeFactors.card (decide (∀ p ∈ d.primeFactors, p%4=3)) := by
  induction d using induction_on_primes with
  | zero => simp at od
  | one => norm_num [residues,cyclotomic_two]
  | prime_mul p a hp ih =>
    obtain ⟨co,_,sa⟩ := Nat.squarefree_mul_iff.mp sf
    have oa := od.of_dvd_nat (dvd_mul_left a p)
    have op := Nat.odd_iff.mp (od.of_dvd_nat (dvd_mul_right p a))
    have nd : ¬p∣2*a := by
      intro h
      rcases hp.dvd_mul.mp h with u|u
      · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp u
        omega
      · exact (hp.coprime_iff_not_dvd.mp co) u
    have pn : p∉a.primeFactors := fun hm => (hp.coprime_iff_not_dvd.mp co) (Nat.dvd_of_mem_primeFactors hm)
    have pf : (p*a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero sa.ne_zero,hp.primeFactors,Finset.singleton_union]
    rw [pf,Finset.card_insert_of_notMem pn]
    simp only [Finset.forall_mem_insert]
    rw [show decide (p%4=3 ∧ ∀ x∈a.primeFactors, x%4=3) =
      (decide (p%4=3) && decide (∀ x∈a.primeFactors, x%4=3)) by
        by_cases h : p%4=3 <;> simp [h]]
    apply residue_step
    all_goals
      have known := (ih oa sa).symm
      have e2 := step_mod_five hp nd (2:ZMod 5)
      have e3 := step_mod_five hp nd (3:ZMod 5)
      have red (u : ZMod 5) (unit : u^4=1) : u^p=u^(p%4) := by
        conv_lhs => rw [←Nat.mod_add_div p 4,pow_add,pow_mul,unit,one_pow,mul_one]
      rw [red 2 (by decide)] at e2
      rw [red 3 (by decide)] at e3
      rw [known]
      rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;>
        simp [h] at * <;> first | exact e2 | exact e3

/-- A prime cyclotomic block at a nontrivial squarefree divisor of the
companion index requires exactly two primes, both 3 modulo 4. -/
theorem prime_block_exception {n D d : ℕ} (C : Core n D) (hd : d∣D)
    (big : 1<d) (sf : Squarefree d) (prime : (block d).Prime) :
    d.primeFactors.card=2 ∧ ∀ p∈d.primeFactors, p%4=3 := by
  obtain ⟨q,_,hq,dv,qr,_,_⟩ := squarefree_five_source C hd big sf
  have same := (Nat.prime_dvd_prime_iff_eq hq prime).mp dv
  subst q
  have residue := congrArg Prod.fst (block_residues (C.odd.of_dvd_nat hd) sf)
  simp only [←block_cast] at residue
  have eq : (block d : ZMod 5) = 4 :=
    (ZMod.natCast_eq_natCast_iff' (block d) 4 5).mpr (by omega)
  rw [eq] at residue
  have detect (k : ℕ) (a : Bool) (he : (4:ZMod 5) = (residues k a).1) : k=2 ∧ a=true := by
    cases a with
    | false => exact False.elim ((by decide : (4:ZMod 5)≠1) he)
    | true =>
      match k with
      | 0 => exact False.elim ((by decide : (4:ZMod 5)≠3) he)
      | 1 => exact False.elim ((by decide : (4:ZMod 5)≠3) he)
      | 2 => exact ⟨rfl,rfl⟩
      | k+3 => exact False.elim ((by decide : (4:ZMod 5)≠1) he)
  obtain ⟨card,yes⟩ := detect _ _ residue
  exact ⟨card,of_decide_eq_true yes⟩

/-- These divisors force at least two different primes of the same exact order. -/
def mustSplit (d : ℕ) : Prop :=
  1<d ∧ Squarefree d ∧ ¬(d.primeFactors.card=2 ∧ ∀ p∈d.primeFactors, p%4=3)

theorem split_divisor_count {n D : ℕ} (C : Core n D) :
    letI := Classical.propDecidable
    D.divisors.card+(D.divisors.filter mustSplit).card ≤ (2^D+1).primeFactors.card := by
  classical
  let S := (2^D+1).primeFactors
  let ord (q : ℕ) := orderOf (2:ZMod q)/2
  let fiber (d : ℕ) := S.filter (fun q => ord q=d)
  have cost (d : ℕ) (mem : d∈D.divisors) : 1+(if mustSplit d then 1 else 0) ≤ (fiber d).card := by
    have dd := Nat.dvd_of_mem_divisors mem
    have place (q : ℕ) (hq : q.Prime) (dv : q∣2^D+1) (o : orderOf (2:ZMod q)=2*d) : q∈fiber d := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,dv,Nat.succ_ne_zero _⟩,?_⟩
      dsimp [ord]; rw [o]; omega
    split_ifs with bonus
    · obtain ⟨big,sq,exc⟩ := bonus
      have bad := fun h => exc (prime_block_exception C dd big sq h)
      have sd := (block_dvd (d:=d) (by omega)).trans (OddFiveSeeds.odd_divisor_seed (b:=2) C.odd dd)
      have square := C.square.squarefree_of_dvd sd
      have many : ¬IsPrimePow (block d) := fun h => bad (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨square,h⟩)
      have mod := block_mod_eight d (C.odd.of_dvd_nat dd) sq
      obtain ⟨p,pm,q,qm,ne⟩ := Finset.one_lt_card.mp (Finset.one_lt_card_iff_nontrivial.mpr
          ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (show 2≤block d by omega)).mp many))
      have lift {q : ℕ} (hm : q∈(block d).primeFactors) : q∈fiber d := by
        obtain ⟨hq,dv,_⟩ := Nat.mem_primeFactors.mp hm
        exact place q hq (dv.trans sd) (block_order hq dv dd C.odd C.square)
      exact Finset.one_lt_card.mpr ⟨p,lift pm,q,lift qm,ne⟩
    · obtain ⟨p,hp,_,dv,ord'⟩ := EvenFiveOrders.binary_primitive C.odd C.square d dd
      push_cast at ord'
      exact Finset.card_pos.mpr ⟨p,place p hp dv ord'⟩
  calc D.divisors.card+(D.divisors.filter mustSplit).card
          = ∑ d∈D.divisors,(1+(if mustSplit d then 1 else 0)) := by
              rw [Finset.sum_add_distrib,Finset.card_filter]; simp
       _ ≤ ∑ d∈D.divisors,(fiber d).card := Finset.sum_le_sum cost
       _ = (S.filter (fun q => ord q∈D.divisors)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
       _ ≤ S.card := Finset.card_le_card (Finset.filter_subset ..)

#print axioms split_divisor_count
#print axioms prime_block_exception
end FermatSquarefree
