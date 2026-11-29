import OddBinaryJointBounds
namespace OddBinarySources
open Polynomial FermatSquarefree

/-- Values at the two primitive fourth roots in the field of five elements. -/
private def state (k : ℕ) : ZMod 5 × ZMod 5 :=
  match k with
  | 0 => (3,4)
  | 1 => (3,2)
  | 2 => (4,4)
  | _ => (1,1)

private theorem unit_state (k : ℕ) : (state k).1≠0 ∧ (state k).2≠0 := by
  rcases k with _|k
  · decide
  rcases k with _|k
  · decide
  rcases k with _|k <;> simp only [state] <;> decide

private theorem swap_state (k : ℕ) : (state (k+1)).1*(state k).1=(state k).2 ∧
    (state (k+1)).2*(state k).2=(state k).1 := by
  rcases k with _|k
  · decide
  rcases k with _|k
  · decide
  rcases k with _|k <;> simp only [state] <;> decide

private def scores (d : ℕ) : ZMod 5 × ZMod 5 :=
  if ∃ p∈d.primeFactors, p%4=1 then (1,1) else state d.primeFactors.card

private theorem block_scores (d : ℕ) (od : Odd d) (sf : Squarefree d) :
    (cyclotomic (2*d) (ZMod 5)).eval 2=(scores d).1 ∧
    (cyclotomic (2*d) (ZMod 5)).eval 3=(scores d).2 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction d using induction_on_primes with
  | zero => simp at od
  | one => norm_num [scores,state,cyclotomic_two]
  | prime_mul p a pp ih =>
    obtain ⟨co,_,sa⟩ := Nat.squarefree_mul_iff.mp sf
    have oa := od.of_dvd_nat (dvd_mul_left a p)
    have op := od.of_dvd_nat (dvd_mul_right p a)
    have p2 : p≠2 := by rintro rfl;exact (by decide : ¬Odd 2) op
    have nd : ¬p∣2*a := by
      intro hd
      rcases pp.dvd_mul.mp hd with u|u
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp u)
      · exact (pp.coprime_iff_not_dvd.mp co) u
    obtain ⟨ia,ib⟩ := ih oa sa
    have base (x : ZMod 5) := congrArg (fun f : (ZMod 5)[X] => f.eval x)
      (cyclotomic_expand_eq_cyclotomic_mul pp nd (ZMod 5))
    simp only [expand_eval,eval_mul] at base
    have ps : (p*a).primeFactors=insert p a.primeFactors := by
      rw [Nat.primeFactors_mul pp.ne_zero sa.ne_zero,pp.primeFactors,Finset.singleton_union]
    have pa : p∉a.primeFactors := fun mem => pp.coprime_iff_not_dvd.mp co (Nat.dvd_of_mem_primeFactors mem)
    have ex : (∃ r∈(p*a).primeFactors, r%4=1) ↔ p%4=1 ∨ ∃ r∈a.primeFactors, r%4=1 := by simp [ps]
    have red (x : ZMod 5) (unit : x^4=1) : x^p=x^(p%4) := by
      conv_lhs => rw [←Nat.mod_add_div p 4,pow_add,pow_mul,unit,one_pow,mul_one]
    have b2 := base 2
    have b3 := base 3
    rw [red 2 (by decide)] at b2
    rw [red 3 (by decide)] at b3
    rw [ia] at b2
    rw [ib] at b3
    rw [show 2*(p*a)=2*a*p by ring]
    have nz : (scores a).1≠0 ∧ (scores a).2≠0 := by
      dsimp [scores];split_ifs
      · decide
      · exact unit_state _
    have solve {x y z : ZMod 5} (n : z≠0) (h : x*z=y*z) := (mul_right_cancel₀ n h)
    by_cases one : p%4=1
    · have ed : scores (p*a)=(1,1) := if_pos (ex.mpr (Or.inl one))
      rw [one,pow_one,ia] at b2
      rw [one,pow_one,ib] at b3
      rw [ed]
      exact ⟨solve nz.1 (by simpa only [one_mul] using b2.symm),solve nz.2 (by simpa only [one_mul] using b3.symm)⟩
    · have three : p%4=3 := by have := Nat.odd_iff.mp op;omega
      rw [three,show (2:ZMod 5)^3=3 by decide,ib] at b2
      rw [three,show (3:ZMod 5)^3=2 by decide,ia] at b3
      by_cases some : ∃ r∈a.primeFactors, r%4=1
      · have ed : scores (p*a)=(1,1) := if_pos (ex.mpr (Or.inr some))
        have ea : scores a=(1,1) := if_pos some
        rw [ea] at b2 b3
        simpa only [ed,mul_one] using And.intro b2.symm b3.symm
      · have ed : scores (p*a)=state (a.primeFactors.card+1) := by
          rw [scores,if_neg ((fun h => (ex.mp h).elim one some) : ¬∃ r∈(p*a).primeFactors, r%4=1),ps,Finset.card_insert_of_notMem pa]
        have ea : scores a=state a.primeFactors.card := if_neg some
        rw [ea] at b2 b3 nz
        rw [ed]
        have sw := swap_state a.primeFactors.card
        exact ⟨solve nz.1 (b2.symm.trans sw.1.symm),solve nz.2 (b3.symm.trans sw.2.symm)⟩

/-- A prime cyclotomic block is possible only at a product of two distinct primes
both congruent to three modulo four. -/
theorem necessary_singleton_shape {n d : ℕ} (C : Core n d) {s : ℕ} (sd : s∣d) (big : 1<s)
    (sf : Squarefree s) (pr : (block s).Prime) :
    s.primeFactors.card=2 ∧ ∀ p∈s.primeFactors, p%4=3 := by
  obtain ⟨q,_,qp,qb,qr,_,_⟩ := squarefree_five_source C sd big sf
  have eq := (Nat.prime_dvd_prime_iff_eq qp pr).mp qb
  have value : ((block s : ℕ):ZMod 5)=4 := by
    apply (ZMod.natCast_eq_natCast_iff' (block s) 4 5).mpr
    omega
  rw [block_cast,(block_scores s (C.odd.of_dvd_nat sd) sf).1] at value
  have none : ¬∃ p∈s.primeFactors, p%4=1 := by
    intro yes
    rw [scores,if_pos yes] at value
    exact (by decide : (1:ZMod 5)≠4) value
  rw [scores,if_neg none] at value
  have size (k : ℕ) (hk : (state k).1=4) : k=2 := by
    rcases k with _|k
    · exact ((by decide : (state 0).1≠4) hk).elim
    rcases k with _|k
    · exact ((by decide : (state 1).1≠4) hk).elim
    rcases k with _|k
    · rfl
    · exact ((by decide : (1:ZMod 5)≠4) hk).elim
  refine ⟨size _ value,?_⟩
  intro p pm
  have od := (C.odd.of_dvd_nat sd).of_dvd_nat (Nat.dvd_of_mem_primeFactors pm)
  have one : p%4≠1 := fun a => none ⟨p,pm,a⟩
  have := Nat.odd_iff.mp od
  omega
end OddBinarySources
