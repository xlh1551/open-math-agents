import FiveNoFiveBinary
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
namespace FiveNoFive

theorem seed_squarefree {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    Squarefree (2^(padicValNat 2 n)+1) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp dv
  have part := (dvd_mul_right p p).trans dv
  have p2 : p≠2 := by
    rintro rfl
    have res := D.residue
    have even := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega)
    omega
  have cop := Nat.coprime_two_right.mpr (pp.odd_of_ne_two p2)
  have sq : p^2∣n := (cop.pow_left 2).dvd_of_dvd_mul_left (by simpa only [pow_two] using dv.trans (seed D))
  exact repeated_avoids_seed D ((D.repeated p).mpr ⟨pp,p2,sq⟩) part

theorem mem_of_repeated {n z : ℕ} {S : Finset ℕ} (D : Data n S) (zm : z∈S) : z∈n.primeFactors := by
  obtain ⟨zp,_,sq⟩ := (D.repeated z).mp zm
  exact Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z two_ne_zero).trans sq,D.perfect.2.ne'⟩

theorem odd_layer {n b q k u : ℕ} {S : Finset ℕ} (D : Data n S)
    (bm : b∈n.primeFactors) (qp : q.Prime) (q2 : q≠2)
    (dv : q∣b^k+1) (ex : n.factorization b=k*u) (uo : Odd u) : q∣n := by
  have lift := uo.nat_add_dvd_pow_add_pow (b^k) 1
  simp only [one_pow,←pow_mul,←ex] at lift
  exact to_n qp q2 ((dv.trans lift).trans (by simpa only [Nat.add_comm 1] using shift D bm))

theorem all_repeated_even {n z : ℕ} {S : Finset ℕ} (D : Data n S) (zm : z∈S) :
    n.factorization z%2=0 := by
  by_cases r : z%3=2
  · exact D.evenRepeated z zm r
  have alt : z=19 ∨ z=79 := by
    rcases D.shape with eq|eq <;> rw [eq] at zm <;> simp only [Finset.mem_insert,Finset.mem_singleton] at zm <;> omega
  by_contra ne
  have odd : Odd (n.factorization z) := Nat.odd_iff.mpr (by omega)
  exact D.noFive (odd_layer (k:=1) D (mem_of_repeated D zm) Nat.prime_five (by decide)
    (by rcases alt with rfl|rfl <;> decide) (one_mul _).symm odd)

theorem ordinary_successor {n p q : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (ns : p∉S) (pn : p∣n) (qp : q.Prime) (q2 : q≠2) (dv : q∣p+1) : q∣n := by
  have h := shift D (Nat.mem_primeFactors.mpr ⟨pp,pn,D.perfect.2.ne'⟩)
  rw [simple D pp p2 pn ns,pow_one,Nat.add_comm 1] at h
  exact to_n qp q2 (dv.trans h)

theorem repeated_shift_source {n r z : ℕ} {S : Finset ℕ} (D : Data n S) (zm : z∈S)
    (rp : r.Prime) (r2 : r≠2) (dv : r∣1+z^(n.factorization z)) : r%4=1 := by
  let : Fact r.Prime := ⟨rp⟩
  have ev := all_repeated_even D zm
  have ex : n.factorization z=(n.factorization z/2)*2 := by omega
  have red := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at red
  let x : ZMod r := (z:ZMod r)^(n.factorization z/2)
  have sq : x^2 = -1 := by
    dsimp [x]
    rw [←pow_mul,←ex]
    linear_combination red
  have ord : orderOf x=4 := by
    have bad : (-1:ZMod r)≠1 := by
      intro eq
      have two : ((2:ℕ):ZMod r)=0 := by push_cast;linear_combination -eq
      exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp two))
    apply orderOf_eq_prime_pow (p:=2) (n:=1)
    · simpa only [pow_one,sq] using bad
    · change x^(2*2)=1
      rw [pow_mul,sq];norm_num
  have nz : x≠0 := fun zero => by simp [zero] at sq
  have divides := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at divides
  have := rp.two_le
  omega

end FiveNoFive
