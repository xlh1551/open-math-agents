import FiveNoFiveSupplierBudget

namespace FiveNoFive
open Polynomial Finset FermatSquarefree

private theorem eval_add_prime {m p : ℕ} (hp : p.Prime) (nd : ¬p∣m) (v : ZMod 5) :
    (cyclotomic (m*p) (ZMod 5)).eval v * (cyclotomic m (ZMod 5)).eval v =
    (cyclotomic m (ZMod 5)).eval (v^p) := by
  have e := congrArg (fun f : (ZMod 5)[X] => f.eval v)
    (cyclotomic_expand_eq_cyclotomic_mul hp nd (ZMod 5))
  simpa only [expand_eval,eval_mul] using e.symm

private theorem swap_power {p : ℕ} (h : p%4=3) (v : ZMod 5) (unit : v^4=1) :
    v^p=v^3 := by
  conv_lhs => rw [←Nat.mod_add_div p 4,pow_add,pow_mul,unit,one_pow,mul_one,h]

theorem pair_block_mod_five {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (ne : p≠r)
    (p4 : p%4=3) (r4 : r%4=3) : block (p*r)%5=4 := by
  have pn : ¬p∣2 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h;omega
  have rn : ¬r∣2*p := by
    intro h
    rcases hr.dvd_mul.mp h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      omega
    · exact ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
  have e := eval_add_prime hp pn (2:ZMod 5)
  have f := eval_add_prime hp pn (3:ZMod 5)
  have g := eval_add_prime hr rn (2:ZMod 5)
  rw [swap_power p4 2 (by decide)] at e
  rw [swap_power p4 3 (by decide)] at f
  rw [swap_power r4 2 (by decide),show (2:ZMod 5)^3=3 by decide] at g
  rw [cyclotomic_two] at e f
  simp only [eval_add, eval_X, eval_one] at e f
  have deduce (x y z : ZMod 5) (ex : x*(2+1)=2^3+1) (fy : y*(3+1)=3^3+1)
      (gz : z*x=y) : z=4 := by revert x y z;decide
  have value := deduce _ _ _ e f g
  rw [Nat.mul_assoc,←block_cast] at value
  exact (ZMod.natCast_eq_natCast_iff' (block (p*r)) 4 5).mp (by simpa using value)

private theorem pair_factor {n p r q : ℕ} {S : Finset ℕ} (D : Data n S)
    (dvd : p*r∣padicValNat 2 n) (p0 : 0<p*r) (qp : q.Prime) (qb : q∣block (p*r)) :
    q∈ordinary n S ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*(p*r) ∧ q%5≠4 := by
  let a := padicValNat 2 n
  have res := D.residue
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp[a];omega)
  have div := qb.trans ((block_dvd p0).trans (OddFiveSeeds.odd_divisor_seed (b:=2) odd dvd))
  have q2 : q≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show a≠0 by dsimp[a];omega)
    omega
  have qn := to_n qp q2 (div.trans (seed D))
  have ns := fun s => repeated_avoids_seed D s div
  refine ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩,
    div,block_order qp qb dvd odd (seed_squarefree D),?_⟩
  intro h
  exact D.noFive (ordinary_successor D qp q2 ns qn (by decide : Nat.Prime 5) (by decide) (by omega))

theorem pair_two_nontrivial_residues {n p r : ℕ} {S : Finset ℕ} (D : Data n S)
    (hp : p.Prime) (hr : r.Prime) (ne : p≠r) (p4 : p%4=3) (r4 : r%4=3)
    (dvd : p*r∣padicValNat 2 n) :
    2 ≤ ((block (p*r)).primeFactors.filter (fun q => q%5=2 ∨ q%5=3)).card := by
  let B := block (p*r)
  have modB := pair_block_mod_five hp hr ne p4 r4
  have bp : B≠0 := by change B%5=4 at modB;omega
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have pos := Nat.mul_pos hp.pos hr.pos
  have sq : Squarefree B := (seed_squarefree D).squarefree_of_dvd
    ((block_dvd pos).trans (OddFiveSeeds.odd_divisor_seed (b:=2) od dvd))
  let T := B.primeFactors.filter (fun q => q%5=2 ∨ q%5=3)
  have prod : (∏ q∈B.primeFactors, (q : ZMod 5))=4 := by
    rw [←Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq]
    exact (ZMod.natCast_eq_natCast_iff' B 4 5).mpr (by simpa [B] using modB)
  have trivial (q : ℕ) (qm : q∈B.primeFactors) (out : q∉T) : (q:ZMod 5)=1 := by
    obtain ⟨qp,qb,_⟩ := Nat.mem_primeFactors.mp qm
    obtain ⟨oq,hit,_,nf⟩ := pair_factor D dvd pos qp qb
    have q0 : q%5≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) qp).mp (Nat.dvd_of_mod_eq_zero h)
      have qn := Nat.dvd_of_mem_primeFactors (mem_filter.mp oq).1
      exact D.noFive (eq.symm ▸ qn)
    have nt : ¬(q%5=2 ∨ q%5=3) := fun t => out (mem_filter.mpr ⟨qm,t⟩)
    exact (ZMod.natCast_eq_natCast_iff' q 1 5).mpr (by omega)
  change 2≤T.card
  by_contra! lt
  by_cases empty : T=∅
  · have triv : (∏ q∈B.primeFactors, (q:ZMod 5))=1 :=
      prod_eq_one (fun q qm => trivial q qm (by simp [empty]))
    exact (by decide : (1:ZMod 5)≠4) (triv.symm.trans prod)
  obtain ⟨q,eq⟩ := card_eq_one.mp (show T.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty);omega)
  have qm : q∈T := eq ▸ mem_singleton_self q
  have qf := (mem_filter.mp qm).1
  have only : (∏ i∈B.primeFactors, (i:ZMod 5))=(q:ZMod 5) :=
    prod_eq_single q (fun i hi ne => trivial i hi (by simpa [eq] using ne)) (fun h => (h qf).elim)
  have val : q%5=4 := (ZMod.natCast_eq_natCast_iff' q 4 5).mp (only.symm.trans prod)
  exact (pair_factor D dvd pos (Nat.prime_of_mem_primeFactors qf) (Nat.dvd_of_mem_primeFactors qf)).2.2.2 val

end FiveNoFive
#print axioms FiveNoFive.pair_block_mod_five
#print axioms FiveNoFive.pair_two_nontrivial_residues
