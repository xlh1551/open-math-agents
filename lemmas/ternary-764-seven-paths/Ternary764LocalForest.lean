import Ternary764SevenModEight
open Finset
namespace Ternary764
set_option maxRecDepth 14000

theorem child_lt {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q r : ℕ}
    (qm : q∈S) (rm : r∈S) (dv : r∣q+1) : r<q := by
  have qb := (H.primes q qm).2
  obtain ⟨rp,rb⟩ := H.primes r rm
  have qo := Nat.odd_iff.mp ((H.primes q qm).1.odd_of_ne_two (by omega))
  have even : 2*((q+1)/2)=q+1 := by omega
  have hdiv := (rp.dvd_mul.mp (even ▸ dv)).resolve_left (fun h => (not_le_of_gt (by omega : 2<r)) (Nat.le_of_dvd (by decide) h))
  have := Nat.le_of_dvd (show 0<(q+1)/2 by omega) hdiv
  omega

theorem Path.append_edge {S : Finset ℕ} {n q r u : ℕ} (path : Path S n q r)
    (rm : r∈S) (um : u∈S) (ur : u<r) (dv : u∣r+1) : Path S (n+1) q u := by
  induction path with
  | nil membership => exact Path.step membership ur dv (Path.nil um)
  | step membership lt divides _ ih => exact Path.step membership lt divides (ih rm ur dv)

/-- Keep the descendants of an arbitrary support prime and the bounded part
needed by the ternary source. Discarding the binary source preserves divisibility. -/
theorem local_forest {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q : ℕ} (qm : q∈S) :
    ∃ T⊆S, q∈T ∧ Completion 1 k T ∧
      ∀ r∈T, 3^764+1 < r → ∃ n, Path S n q r := by
  classical
  let C := 3^764+1
  let T := S.filter (fun r => r≤C ∨ ∃ n, Path S n q r)
  have sub : T⊆S := Finset.filter_subset .. 
  have closed : ∀ r∈S, ∀ u∈T, r∣u+1 → r∈T := by
    intro r rs u ut rd
    obtain ⟨us,origin⟩ := Finset.mem_filter.mp ut
    have lt := child_lt H us rs rd
    apply Finset.mem_filter.mpr
    refine ⟨rs,?_⟩
    rcases origin with bound|⟨n,p⟩
    · exact Or.inl (lt.le.trans bound)
    · exact Or.inr ⟨n+1,p.append_edge us rs lt rd⟩
  let D := C*∏r∈T,(r+1)
  have fromS : D∣B*(3^764+1)*∏r∈S,(r+1) := Nat.mul_dvd_mul (dvd_mul_left ..)
    (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have cop : D.Coprime (∏w∈S\T,w) := Nat.coprime_prod_right_iff.mpr (by
    intro r rm
    obtain ⟨rs,rt⟩ := Finset.mem_sdiff.mp rm
    have rp := (H.primes r rs).1
    apply (rp.coprime_iff_not_dvd.mpr ?_).symm
    intro rd
    rcases rp.dvd_mul.mp rd with seed|edge
    · exact rt (Finset.mem_filter.mpr ⟨rs,Or.inl (Nat.le_of_dvd (Nat.succ_pos _) seed)⟩)
    · obtain ⟨u,ut,du⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp edge
      exact rt (closed r rs u ut du))
  have full := fromS.trans H.divides
  rw [←Finset.prod_sdiff (f:=fun x : ℕ => x) sub] at full
  have perm : 2^k*3^764*((∏w∈S\T,w)*(∏w∈T,w))=(2^k*3^764*(∏w∈T,w))*(∏w∈S\T,w) := by ring
  change D∣2^k*3^764*((∏w∈S\T,w)*(∏w∈T,w)) at full
  rw [perm] at full
  refine ⟨T,sub,Finset.mem_filter.mpr ⟨qm,Or.inr ⟨0,Path.nil qm⟩⟩,
    ⟨fun r rm => H.primes r (sub rm),?_⟩,?_⟩
  · simpa only [one_mul] using cop.dvd_of_dvd_mul_right full
  · intro r rm large
    exact (Finset.mem_filter.mp rm).2.resolve_left (not_le_of_gt large)

/-- The residue-class obstruction occurs on a descendant path from every
sufficiently large prime in the support. The path may have length zero. -/
theorem local_seven (L : ℕ) : ∃ Q : ℕ, ∀ {B k : ℕ} {S : Finset ℕ},
    Completion B k S → ∀ q∈S, Q<q →
    ∃ r∈S, L<r ∧ r%8=7 ∧ ∃ n, Path S n q r := by
  let R := max L (3^764+1)
  refine ⟨Forest.chainBound (Forest.stage R 3 (2*(R+1)+3*764+1)),?_⟩
  intro B k S H q qm gt
  obtain ⟨T,sub,qt,HT,reach⟩ := local_forest H qm
  by_contra! no
  have cap : ∀ r∈T, 8∣r+1 → r≤R := by
    intro r rm dv
    by_contra! large
    have ltr := (le_max_left L (3^764+1)).trans_lt large
    obtain ⟨n,walk⟩ := reach r rm ((le_max_right ..).trans_lt large)
    exact no r (sub rm) ltr (by omega) n walk
  exact (not_le_of_gt gt) (Forest.bounded_by_sevens HT cap q qt)

theorem binary_seven_descendant (L : ℕ) : ∃ P : ℕ, ∀ t d k : ℕ, Odd d → P<d →
    ∀ S : Finset ℕ, Completion (binarySeed t d) k S →
      ∃ q∈S, q∣binarySeed t d ∧ ∃ r∈S, L<r ∧ r%8=7 ∧ ∃ n, Path S (n+1) q r := by
  obtain ⟨Q,localSeven⟩ := local_seven L
  obtain ⟨P,witness⟩ := unbounded_children Q
  refine ⟨P,?_⟩
  intro t d k odd above S H
  obtain ⟨q,qm,u,um,_,_,big,uq,qd,ud⟩ := witness t d k odd above S H
  obtain ⟨r,rm,lt,res,n,walk⟩ := localSeven H u um big
  exact ⟨q,qm,qd,r,rm,lt,res,n,Path.step qm uq ud walk⟩

end Ternary764
