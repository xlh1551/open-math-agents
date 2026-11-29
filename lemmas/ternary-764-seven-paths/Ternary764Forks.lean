import Ternary764Deeper
open Finset
namespace Ternary764
namespace Forest

def kids (S : Finset ℕ) (q : ℕ) := S.filter (fun r => r ∣ q+1)
def fork (S : Finset ℕ) := S.filter (fun q => 2 ≤ (kids S q).card)
def leaf (S : Finset ℕ) := S.filter (fun q => (kids S q).card = 0)
def supplier (S : Finset ℕ) := S.filter (fun q => 3 ∣ q+1)
def high (S : Finset ℕ) := S.filter (fun q => 8 ∣ q+1)

theorem supplier_count {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) :
    (supplier S).card ≤ 764 := by
  have sub : supplier S ⊆ S := Finset.filter_subset .. 
  have dvd : 3^(supplier S).card ∣ ∏ q∈S,(q+1) := by
    have each := Finset.prod_dvd_prod_of_dvd (s:=supplier S) (fun _ => 3) (fun q => q+1)
      (fun _ qm => (Finset.mem_filter.mp qm).2)
    exact (by simpa using each : 3^(supplier S).card ∣ ∏q∈supplier S,(q+1)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have cop : (3:ℕ).Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr fun q qm =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun d => (show q≠3 by have := (H.primes q qm).2;omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (H.primes q qm).1).mp d).symm)
  have total := (dvd.trans (dvd_mul_left ..)).trans H.divides
  have stage := (cop.pow_left (supplier S).card).dvd_of_dvd_mul_right total
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp
    ((((show Nat.Coprime 3 2 by decide).pow_left (supplier S).card).pow_right k).dvd_of_dvd_mul_left stage)

theorem fork_count {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) :
    (fork S).card ≤ (leaf S).card := by
  have dis : (S : Set ℕ).PairwiseDisjoint (kids S) := by
    intro q qm u um ne
    apply Finset.disjoint_left.mpr
    intro r qr ur
    obtain ⟨rm,rd⟩ := Finset.mem_filter.mp qr
    exact ne (child_unique H qm um (H.primes r rm).1 (H.primes r rm).2 rd (Finset.mem_filter.mp ur).2)
  have sub : S.biUnion (kids S) ⊆ S := by
    intro r rm
    obtain ⟨q,_,qr⟩ := Finset.mem_biUnion.mp rm
    exact (Finset.mem_filter.mp qr).1
  have edges := Finset.card_le_card sub
  rw [Finset.card_biUnion dis] at edges
  have weights : (S.filter (fun q => (kids S q).card ≠ 0)).card + (fork S).card ≤ ∑q∈S,(kids S q).card := by
    unfold fork
    simp only [Finset.card_filter, ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q qm
    split_ifs <;> omega
  have split := Finset.card_filter_add_card_filter_not (s:=S) (fun q => (kids S q).card=0)
  change (S.filter (fun q => ¬ (kids S q).card=0)).card + (fork S).card ≤ _ at weights
  unfold leaf
  omega

/-- With no factor 3 or 8 and at most one child, the successor is 2r or 4r. -/
theorem unary {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q : ℕ} (qm : q∈S)
    (three : ¬3∣q+1) (eight : ¬8∣q+1) (degree : (kids S q).card ≤ 1) :
    ∃ r∈S, q+1=2*r ∨ (q+1=4*r ∧ 3∣r+1) := by
  have qb := (H.primes q qm).2
  have qo := Nat.odd_iff.mp ((H.primes q qm).1.odd_of_ne_two (by omega))
  have split : ∃ e v : ℕ, (e=2 ∨ e=4) ∧ q+1=e*v ∧ ¬2∣v ∧ 1<v := by
    by_cases four : 4∣q+1
    · exact ⟨4,(q+1)/4,Or.inr rfl,by omega,by omega,by omega⟩
    · exact ⟨2,(q+1)/2,Or.inl rfl,by omega,by omega,by omega⟩
  obtain ⟨e,v,ev,eq,oddv,big⟩ := split
  have vd : v∣q+1 := eq ▸ dvd_mul_left .. 
  have vv : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro r rp rs
    have rd := (dvd_mul_right r r).trans rs
    have r2 : r≠2 := fun h => oddv (h ▸ rd)
    have r3 : r≠3 := fun h => three (h ▸ rd.trans vd)
    exact no_square H rp (by have := rp.two_le;omega)
      (((rs.trans vd).trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) qm)).trans (dvd_mul_left ..)))
  have sub : v.primeFactors ⊆ kids S q := by
    intro r rm
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
    have r2 : r≠2 := fun h => oddv (h ▸ rd)
    have r3 : r≠3 := fun h => three (h ▸ rd.trans vd)
    exact Finset.mem_filter.mpr ⟨child_member H qm rp (by have := rp.two_le;omega) (rd.trans vd),rd.trans vd⟩
  have nonempty := Nat.nonempty_primeFactors.mpr big
  have one := ((Finset.card_le_card sub).trans degree).antisymm (Finset.card_pos.mpr nonempty)
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp one
  have rm := sub (show r∈v.primeFactors by rw [hr];simp)
  have val := Nat.prod_primeFactors_of_squarefree vv
  rw [hr,Finset.prod_singleton] at val
  have rmem := (Finset.mem_filter.mp rm).1
  refine ⟨r,rmem,?_⟩
  rcases ev with rfl|rfl
  · exact Or.inl (by simpa only [val] using eq)
  · right
    have form : q+1=4*r := by simpa only [val] using eq
    have q3 := (H.primes q qm).1.eq_one_or_self_of_dvd 3
    have r3 := (H.primes r rmem).1.eq_one_or_self_of_dvd 3
    have rb := (H.primes r rmem).2
    have qn : ¬ 3 ∣ q := fun d => by rcases q3 d with z|z <;> omega
    have qres : q%3=1 := by
      have nz : q%3≠0 := fun hit => qn (Nat.dvd_iff_mod_eq_zero.mpr hit)
      have n2 : q%3≠2 := by
        intro hit
        apply three
        exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod,hit])
      omega
    have modEq := congrArg (fun j : ℕ => j%3) form
    simp only [Nat.add_mod q 1 3, Nat.mul_mod 4 r 3, show 4%3=1 by decide, one_mul,
      Nat.mod_mod,qres] at modEq
    have rres : r%3=2 := modEq.symm
    exact ⟨form,Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod,rres])⟩

end Forest
end Ternary764
