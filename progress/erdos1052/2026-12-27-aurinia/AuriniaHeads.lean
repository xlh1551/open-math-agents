import AuriniaState

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p r z w d k b : ℕ} {S T A : Finset ℕ}
variable {q : ℕ}

theorem aur_in (st : AurState T r w d b A k) (qp : q.Prime) (q2 : q≠2)
    (hit : q∣w*(∏ s∈aubSmall T b,s)) (no : ¬q∣shiftProduct (aubSmall T b)) : q∈A := by
  have dv := dvd_mul_of_dvd_right hit (2^k)
  rw [←mul_assoc,st.eq] at dv
  have left := (qp.dvd_mul.mp dv).resolve_right no
  have two : ¬q∣2^d := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    (qp.dvd_of_dvd_pow h))
  obtain ⟨s,sm,sd⟩ := qp.prime.exists_mem_finset_dvd ((qp.dvd_mul.mp left).resolve_left two)
  have eq := (Nat.prime_dvd_prime_iff_eq qp (st.spec _ sm).1).mp sd
  exact eq.symm ▸ sm

theorem aur_out (C : AurContext p S T r z w d) (st : AurState T r w d b A k)
    (qm : q∈T) (new : q∉aubSmall T b) : q∉A := by
  intro m
  obtain ⟨_,qp,_,out⟩ := aub_spec C.cand qm
  have dv : q∣2^k*w*(∏ s∈aubSmall T b,s) := by
    rw [st.eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i : ℕ => i) m) _) _
  rcases qp.dvd_mul.mp dv with left|right
  · rcases qp.dvd_mul.mp left with power|hit
    · have eq := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow power)
      exact out (mem_insert.mpr (.inl eq))
    have eq := (Nat.prime_dvd_prime_iff_eq qp (aur_member C C.wm).1).mp hit
    exact out (mem_insert_of_mem (eq.symm ▸ C.wm))
  obtain ⟨s,sm,sd⟩ := qp.prime.exists_mem_finset_dvd right
  have sp := (aub_spec C.cand (aub_small T b sm)).2.1
  have eq := (Nat.prime_dvd_prime_iff_eq qp sp).mp sd
  exact new (eq.symm ▸ sm)

theorem aur_heads (C : AurContext p S T r z w d) (st : AurState T r w d b A k) :
    let D := aubSmall T b
    (astHeads D).card+(oddCost S T-oddCost S D)≤A.card+1 := by
  intro D
  have sub : astHeads D⊆A := by
    intro q h
    obtain ⟨qm,no⟩ := mem_filter.mp h
    obtain ⟨lo,qp,_⟩ := aub_spec C.cand (aub_small T b qm)
    exact aur_in st qp (by omega)
      (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i : ℕ => i) qm) _) no
  rw [C.cost]
  have count := card_le_card sub
  by_cases zero : oddCost S D=0
  · obtain ⟨wp,w2⟩ := aur_member C C.wm
    have no : ¬w∣shiftProduct D := by
      intro hit
      have nz : shiftProduct D≠0 := (prod_pos (fun _ _ => Nat.succ_pos _)).ne'
      have used := (wp.factorization_pos_of_dvd nz hit).trans_le
        (single_le_sum (f:=charge D) (fun _ _ => Nat.zero_le _) C.wm)
      change 0<oddCost S D at used
      omega
    have wa := aur_in st wp w2 (dvd_mul_right _ _) no
    have fresh : w∉astHeads D := by
      intro h
      exact (aub_spec C.cand (aub_small T b (mem_filter.mp h).1)).2.2.2 (mem_insert_of_mem C.wm)
    have extra := card_le_card (insert_subset wa sub)
    rw [card_insert_of_notMem fresh] at extra
    omega
  omega

#print axioms aur_in
#print axioms aur_out
#print axioms aur_heads

end FiveSeedForest
