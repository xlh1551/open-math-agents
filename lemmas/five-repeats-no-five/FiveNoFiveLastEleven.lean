import FiveNoFiveSixForced
namespace FiveNoFive
open Finset
private theorem only_one {A : Finset ℕ} {f : ℕ → ℕ} (total : ∑p∈A,f p=1) :
    ∃ p∈A,f p=1 ∧ ∀q∈A, q≠p → f q=0 := by
  have exists_pos : ∃ p∈A,0<f p := by
    by_contra! all
    have hz : ∑p∈A,f p=0 := sum_eq_zero (fun p pm => Nat.eq_zero_of_le_zero (all p pm))
    omega
  obtain ⟨p,pm,pos⟩ := exists_pos
  have eq := sum_erase_add (s:=A) f pm
  rw [total] at eq
  refine ⟨p,pm,by omega,?_⟩
  intro q qm ne
  have rhs := single_le_sum (f:=f) (fun i _ => Nat.zero_le (f i)) (mem_erase.mpr ⟨ne,qm⟩ : q∈A.erase p)
  omega

private theorem last_eleven_lower {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2)
    (pm : p∈ordinary n S) (ne : p≠43) (div : 11∣p+1) : 373≤p := by
  by_contra! lt
  obtain ⟨mem,p2,ns⟩ := mem_filter.mp pm
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp mem
  have ep := simple D pp p2 pn ns
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have mod := D.simpleResidue p mem p2 ep
  have non3 : ¬3∣p := by
    intro dvd
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dvd
    exact (by decide : ¬11∣3+1) (eq ▸ div)
  have span : p=43 ∨ p=109 ∨ p=175 ∨ p=241 ∨ p=307 := by omega
  rcases span with h|h|h|h|h
  · exact ne h
  · change p=109 at h
    exact D.noFive (ordinary_successor D pp p2 ns pn (by norm_num1 : Nat.Prime 5) (by decide) (h ▸ (by decide)))
  · exact (by norm_num1 : ¬Nat.Prime 175) (h ▸ pp)
  · change p=241 at h
    exact extra_block D big h13 pm (Or.inr ⟨e11,Or.inr (h ▸ (by decide))⟩)
  · change p=307 at h
    have supplied : 7∣1+p^n.factorization p := by rw [ep,pow_one,h];decide
    have contra := unique_parent_of_seven D h13 mem supplied
    omega

theorem last_eleven {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2) :
    ∃ p∈ordinary n S, 373≤p ∧ (p+1).factorization 11=1 ∧
      ∀q∈ordinary n S, 11∣q+1 ↔ q=43 ∨ q=p := by
  let P := ordinary n S
  let f := fun q : ℕ => (q+1).factorization 11
  have m11 : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have total := ordinary_supply D m11 (by decide)
  change ∑q∈P,f q=n.factorization 11 at total
  rw [e11] at total
  have d43 := (four_forced D big h13).2.2.1
  have m43 : 43∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num1,d43,D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have c43 : f 43=1 := by decide +kernel
  have split := sum_erase_add (s:=P) f m43
  rw [total,c43] at split
  obtain ⟨p,pm,val,only⟩ := only_one (show ∑q∈P.erase 43,f q=1 by omega)
  obtain ⟨ne,inside⟩ := mem_erase.mp pm
  have prime : Nat.Prime 11 := by norm_num1
  have dv : 11∣p+1 := prime.dvd_iff_one_le_factorization (Nat.succ_ne_zero p) |>.mpr (by change 1≤f p;omega)
  refine ⟨p,inside,last_eleven_lower D big h13 e11 inside ne dv,val,?_⟩
  intro q qm
  constructor
  · intro h
    by_contra! bad
    have z := only q (mem_erase.mpr ⟨bad.1,qm⟩) bad.2
    have pos := prime.factorization_pos_of_dvd (Nat.succ_ne_zero q) h
    change 0<f q at pos
    omega
  · rintro (rfl|rfl)
    · decide
    · exact dv
end FiveNoFive
