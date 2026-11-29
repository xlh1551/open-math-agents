import FiveNoFiveDistinctLarge
import FermatSquarefreeSources
namespace FiveNoFive
open Finset

/-- An ordinary binary divisor of exact order 2d that is 3 mod 8
    supplies one of the three repeated primes that is 2 mod 3. -/
theorem supplies_repeated_residue {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (qm : q∈ordinary n S) (q3 : q≠3) (r8 : q%8=3) :
    ∃z∈S, z%3=2 ∧ z∣q+1 := by
  obtain ⟨pm,q2,ns⟩ := mem_filter.mp qm
  obtain ⟨qp,qn,_⟩ := Nat.mem_primeFactors.mp pm
  have ep := simple D qp q2 qn ns
  have mod := D.simpleResidue q pm q2 ep
  have non3 : ¬3∣q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d).symm
  have r3 : q%3=1 := by omega
  let k := (q+1)/4
  have h4 : q+1=4*k := by dsimp [k];omega
  have mk : k%3=2 := by omega
  obtain ⟨z,zp,zk,zr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 k mk
  have z2 : z≠2 := by rintro rfl;dsimp [k] at zk;omega
  have dv : z∣q+1 := zk.trans (h4 ▸ dvd_mul_left _ _)
  have zn := ordinary_successor D qp q2 ns qn zp z2 dv
  have inside : z∈S := by
    by_contra outside
    exact bad_residue D zp z2 zr outside zn
  exact ⟨z,inside,zr,dv⟩

def directedSuppliers (n : ℕ) (S : Finset ℕ) :=
  (ordinary n S).filter (fun q => q%8=3 ∧ q∣2^(padicValNat 2 n)+1 ∧ ∃ z∈S,z%3=2 ∧ z∣q+1)

theorem squarefree_index_supplier {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dd : d∣padicValNat 2 n) (big : 1<d) (sf : Squarefree d) :
    ∃q∈directedSuppliers n S, orderOf (2:ZMod q)=2*d := by
  let a := padicValNat 2 n
  have res := D.residue
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp[a];omega)
  have sd := FermatSquarefree.block_mod_eight d (odd.of_dvd_nat dd) sf
  obtain ⟨q,qp,qb,notone⟩ := FermatSquarefree.prime_factor_not_one
    (by omega : FermatSquarefree.block d≠0) (by decide : 1<8) (by omega : FermatSquarefree.block d%8≠1)
  have ord := FermatSquarefree.block_order qp qb dd odd (seed_squarefree D)
  have seedDiv := qb.trans ((FermatSquarefree.block_dvd (by omega)).trans (OddFiveSeeds.odd_divisor_seed (b:=2) odd dd))
  have q2 : q≠2 := by
    rintro rfl
    have hd := dvd_pow_self 2 (show a≠0 by dsimp[a];omega)
    omega
  have q3 : q≠3 := by
    rintro rfl
    have ord3 : orderOf (2:ZMod 3)∣2 := orderOf_dvd_of_pow_eq_one (by decide)
    rw [ord] at ord3
    have := Nat.le_of_dvd (by decide : 0<2) ord3
    omega
  have inN := to_n qp q2 (seedDiv.trans (seed D))
  have ns := fun qs => repeated_avoids_seed D qs seedDiv
  have oq : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,inN,D.perfect.2.ne'⟩,q2,ns⟩
  have r8 := (binary_source_mod_eight qp q2 odd (by simpa only [Nat.add_comm 1] using seedDiv)).resolve_left notone
  exact ⟨q,mem_filter.mpr ⟨oq,r8,seedDiv,supplies_repeated_residue D oq q3 r8⟩,ord⟩

noncomputable def nontrivialSquarefreeDivisors (a : ℕ) : Finset ℕ := by
  classical
  exact (a.divisors.filter Squarefree).erase 1

theorem count_squarefree_suppliers {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (nontrivialSquarefreeDivisors (padicValNat 2 n)).card ≤ (directedSuppliers n S).card := by
  classical
  let A := nontrivialSquarefreeDivisors (padicValNat 2 n)
  have pick (d : ℕ) (dm : d∈A) : ∃q∈directedSuppliers n S, orderOf (2:ZMod q)=2*d := by
    obtain ⟨unit,mm⟩ := mem_erase.mp dm
    obtain ⟨div,sf⟩ := mem_filter.mp mm
    have pd := Nat.pos_of_mem_divisors div
    exact squarefree_index_supplier D (Nat.dvd_of_mem_divisors div) (by omega) sf
  let f (d : ℕ) := if h:d∈A then (pick d h).choose else 0
  have spec (d : ℕ) (dm : d∈A) : f d∈directedSuppliers n S ∧ orderOf (2:ZMod (f d))=2*d := by
    rw [show f d=(pick d dm).choose from dif_pos dm]
    exact (pick d dm).choose_spec
  apply card_le_card_of_injOn f (fun d dm => (spec d dm).1)
  intro x xm y ym same
  have o := (spec x xm).2
  rw [same,(spec y ym).2] at o
  omega

end FiveNoFive
#print axioms FiveNoFive.squarefree_index_supplier
#print axioms FiveNoFive.count_squarefree_suppliers
