import AuriniaScreen

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

variable {r z w d : ℕ}

theorem aur_large_exception (C : AurContext p S T r z w d) : r≠7296403 := by
  rintro rfl
  have pp := (asc_mem.mp C.cand).2.2.1
  have res := (asc_mem.mp C.cand).2.2.2.2.1
  have pd : p∣6*1216067 := ast_order C.cand C.root C.hit
  rcases pp.dvd_mul.mp pd with little|main
  · have := Nat.le_of_dvd (by decide) little
    have := ast_index C.cand
    omega
  have eq := (Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp main
  omega

theorem aur_multiple (C : AurContext p S T r z w d) {a : ℕ} (multiple : p∣a) :
    aurPow r (r-2) a%r=1 := by
  obtain ⟨lo,rp,_⟩ := aub_spec C.cand C.root
  have pp := (asc_mem.mp C.cand).2.2.1
  have res := (asc_mem.mp C.cand).2.2.2.2.1
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have ord := (aph_order pp odd rp (by omega) (C.hit.trans (arn_factor odd))).1
  have cast : (aurPow r (r-2) a : ZMod r)=((1:ℕ):ZMod r) := by
    rw [aur_cast,Nat.cast_sub (by omega : 2≤r),ZMod.natCast_self,zero_sub,Nat.cast_ofNat,
      Nat.cast_one,←orderOf_dvd_iff_pow_eq_one,ord]
    exact multiple
  exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp cast) (Nat.mod_eq_of_lt rp.one_lt)

-- Pick an inexpensive split of r-1. An unhelpful split can retain
-- a row, but cannot eliminate a genuine root.
def aurFactor (r : ℕ) : ℕ :=
  if r=307 then 17 else if r=9811 then 5 else if r=23065723 then 142381
  else if r=46131667 then 7 else if r=85983067 then 13 else 3

def AurPossible (r : ℕ) : Prop :=
  let a := aurFactor r
  let t := (r-1)/a
  186<r ∧ r≠1627 ∧ r≠7296403 ∧ AurEligible r ∧
    (r-1=a*t → aurPow r (r-2) a%r=1 ∨ aurPow r (r-2) t%r=1)

instance aurPossibleDec (r : ℕ) : Decidable (AurPossible r) := by
  unfold AurPossible
  dsimp only
  infer_instance

theorem aur_possible (C : AurContext p S T r z w d) : AurPossible r := by
  unfold AurPossible
  intro a t
  have bound := aub_root C.cand C.root C.hit C.mod8
  have low := ast_index C.cand
  refine ⟨by omega,fun h => aur_no1627 C.cand (h ▸ C.hit),aur_large_exception C,
    aur_eligible C.cand C.root,?_⟩
  intro eq
  have pd := ast_order C.cand C.root C.hit
  rw [eq] at pd
  exact ((asc_mem.mp C.cand).2.2.1.dvd_mul.mp pd).imp (aur_multiple C) (aur_multiple C)

#print axioms aur_large_exception
#print axioms aur_multiple
#print axioms aur_possible

end FiveSeedForest
