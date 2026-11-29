import FiveNoFivePairBlocks

namespace FiveNoFive
open Polynomial Finset FermatSquarefree

theorem prime_block_formula {p : ℕ} (hp : p.Prime) (p2 : p≠2) :
    3*block p=2^p+1 := by
  have nd := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have eq := congrArg (fun f : ℤ[X] => f.eval 2)
    (cyclotomic_expand_eq_cyclotomic_mul hp nd ℤ)
  simp only [expand_eval,eval_mul,cyclotomic_two,eval_add,eval_X,eval_one] at eq
  have pos := cyclotomic_pos' (2*p) (by decide : (1:ℤ)<2)
  apply Int.ofNat.inj
  dsimp [block]
  push_cast
  rw [abs_of_pos pos]
  linarith

theorem prime_block_shift {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (hp : p.Prime) (pa : p∣padicValNat 2 n) (prime : (block p).Prime) :
    block p∈ordinary n S ∧ 11∣block p+1 ∧ 5∣p-2 ∧ ¬25∣p-2 := by
  let q := block p
  have p6 := index_one_mod_six D hp pa
  have po := hp.two_le
  have od : Odd (p-2) := Nat.odd_iff.mpr (by omega)
  have eq := prime_block_formula hp (by omega)
  change 3*q=2^p+1 at eq
  have step : 2^p=4*2^(p-2) := by
    conv_lhs => rw [show p=2+(p-2) by omega,pow_add]
    rfl
  have eq' : 3*(q+1)=4*(2^(p-2)+1) := by omega
  have r8 := block_mod_eight p (Nat.odd_iff.mpr (by omega)) hp.squarefree
  have hit := (block_dvd hp.pos).trans (binary_lift D pa)
  have q2 : q≠2 := by change q%8=3 at r8;omega
  have q3 : q≠3 := by
    intro h
    rw [h] at eq
    have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤p by omega)
    norm_num1 at lo
    omega
  have qn := to_n prime q2 (hit.trans (seed D))
  have ns := fun m => repeated_avoids_seed D m hit
  have oq : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,qn,D.perfect.2.ne'⟩,q2,ns⟩
  obtain ⟨z,zm,zr,zd⟩ := supplies_repeated_residue D oq q3 r8
  have zp := ((D.repeated z).mp zm).1
  have z2 := ((D.repeated z).mp zm).2.1
  have z4 : ¬z∣4 := fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow (show z∣2^2 from h)))
  have lift : z∣2^(p-2)+1 := (zp.dvd_mul.mp (eq' ▸ zd.trans (dvd_mul_left _ _))).resolve_left z4
  have idx := index_order od lift
  have alt : z=11 ∨ z=17 ∨ z=41 ∨ z=53 := by
    rcases D.shape with h|h <;> rw [h] at zm <;> simp only [mem_insert,mem_singleton] at zm <;> omega
  have small : z=11 := by
    rcases alt with h|rfl|rfl|rfl
    · exact h
    all_goals first | rw [order_17] at idx | rw [order_41] at idx | rw [order_53] at idx
    all_goals omega
  subst z
  rw [order_11] at idx
  refine ⟨oq,zd,idx,?_⟩
  intro div
  have dl := (by decide : 251∣2^25+1).trans (OddFiveSeeds.odd_divisor_seed (b:=2) od div)
  have all : 251∣3*(q+1) := eq' ▸ dl.trans (dvd_mul_left _ _)
  have pr : Nat.Prime 251 := by norm_num1
  have child := (pr.dvd_mul.mp all).resolve_left (by decide)
  exact bad_residue D pr (by decide) (by decide) (outside_actual D (by decide))
    (ordinary_successor D prime q2 ns qn pr (by decide) child)

theorem prime_block_only_seven {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (e11 : n.factorization 11=2)
    (hp : p.Prime) (pa : p∣padicValNat 2 n) :
    (block p).Prime ↔ p=7 := by
  have pm := index_one_mod_six D hp pa
  have p2 := hp.two_le
  have eq := prime_block_formula hp (by omega)
  constructor
  · intro prime
    obtain ⟨oq,dv,_,_⟩ := prime_block_shift D hp pa prime
    rcases ((second_supplier_is_373 D big h13 e11).2.2 (block p) oq).mp dv with h|h
    · rw [h] at eq
      exact Nat.pow_right_injective (by decide : 2≤2) (show 2^p=2^7 by omega)
    · have r8 := block_mod_eight p (Nat.odd_iff.mpr (by omega)) hp.squarefree
      omega
  · rintro rfl
    have val : block 7=43 := by norm_num1 at eq;omega
    exact val ▸ (by decide : Nat.Prime 43)

end FiveNoFive
#print axioms FiveNoFive.prime_block_formula
#print axioms FiveNoFive.prime_block_shift
#print axioms FiveNoFive.prime_block_only_seven
