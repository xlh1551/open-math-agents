import BartoniaFree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b : ℕ} {S : Finset ℕ}

theorem bto_clean (D : Data n S) (seed : BtoSeed n S f) :
    (∀ s∈insert 2 S,¬s∣btoH f) ∧ ¬3∣btoH f := by
  have sq := seed.sq
  rw [bto_form D seed.child] at sq
  constructor
  · intro s sm hit
    have dv := hit.trans (bto_factor D seed.child)
    rcases mem_insert.mp sm with eq|m
    · rw [eq] at dv
      have := seed.all f dvd_rfl
      have even := dvd_pow_self 2 (show 5*f≠0 by omega)
      omega
    rw [bto_base D seed.all m dv] at hit
    exact Nat.squarefree_iff_prime_squarefree.mp sq 11 (by decide)
      (dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 11 hit) _)
  intro hit
  have three : 3∣2^f+1 := by rw [arn_identity seed.child.odd];exact dvd_mul_right _ _
  exact Nat.squarefree_iff_prime_squarefree.mp sq 3 Nat.prime_three
    (mul_dvd_mul three (dvd_mul_of_dvd_right hit _))

theorem bto_positive (D : Data n S) (seed : BtoSeed n S f) (base : 3≤f) :
    0<btoCost n S f := by
  have form := bto_form D seed.child
  have mod : btoH f%8=3 := by
    have lo : 8∣2^f := pow_dvd_pow 2 base
    have hi : 8∣2^(5*f) := pow_dvd_pow 2 (show 3≤5*f by omega)
    have red := congrArg (fun x : ℕ => x%8) form
    change (2^(5*f)+1)%8=((2^f+1)*(11*btoH f))%8 at red
    rw [Nat.mul_mod,show (2^f+1)%8=1 by omega,one_mul] at red
    omega
  obtain ⟨r,rp,dv,ne⟩ := aph_not_one (by omega : 0<btoH f) (by omega)
  obtain ⟨clean,no⟩ := bto_clean D seed
  have out : r∉insert 2 S := fun h => clean _ h dv
  have r2 : r≠2 := fun e => out (mem_insert.mpr (.inl e))
  have r3 : r≠3 := fun e => no (e ▸ dv)
  have odd := (by decide : Odd (5:ℕ)).mul seed.child.odd
  have res := (aph_eight rp r2 odd (dv.trans (bto_factor D seed.child))).resolve_left ne
  have rn := to_n rp r2 ((dvd_mul_of_dvd_left dv _).trans seed.cap)
  have ro : r∈ordinary n S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,D.perfect.2.ne'⟩,r2,
      fun h => out (mem_insert_of_mem h)⟩
  have rm : r∈forest (ordinary n S) (btoH f) :=
    mem_filter.mpr ⟨ro,r,ro,dv,Relation.ReflTransGen.refl⟩
  obtain ⟨z,zm,_,zd⟩ := aph_supplier D ro r3 res
  unfold btoCost
  rw [cost_by_vertex]
  exact (arc_paid D zm zd).trans_le
    (single_le_sum (f:=fun p => oddCost S {p}) (fun _ _ => Nat.zero_le _) rm)

theorem bto_strict (D : Data n S) (seed : BtoSeed n S b) (base : 3≤a) (lt : a<b)
    (div : a∣b) : btoCost n S a<btoCost n S b := by
  obtain ⟨R,eq⟩ := bto_monotone D seed div
  obtain ⟨low,high⟩ := bto_ratio D seed base lt div eq
  have part : R∣btoH b := by rw [eq];exact dvd_mul_left _ _
  obtain ⟨clean,no⟩ := bto_clean D seed
  have paid := bto_paid D (fun s m hit => clean s m (hit.trans part)) (arn_cap seed.cap part)
    (fun h => no (h.trans part)) low high
  have small := seed.sq.squarefree_of_dvd (bto_factor D seed.child)
  have cap := seed.cap
  rw [eq] at cap small
  unfold btoCost
  rw [eq,arn_sum D cap (Nat.coprime_of_squarefree_mul small)]
  exact Nat.lt_add_of_pos_right paid

#print axioms bto_clean
#print axioms bto_positive
#print axioms bto_strict

end FiveSeedForest
