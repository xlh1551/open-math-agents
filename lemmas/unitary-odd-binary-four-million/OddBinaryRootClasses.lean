import OddBinaryRootShape
import QuinaryWallRange
import FourEightRequired
import FiveSparseResidues
namespace OddBinaryIndices
open OddBinarySources FermatSquarefree EvenFiveSource Polynomial
open FourEightSupplier (required)

structure FullGraph (d : ℕ) (S : Finset ℕ) : Prop extends Graph d S where
  fixed : ∀ p∈required, p∈S

theorem large_quinary_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (mo : Odd (padicValNat 2 n)) :
    556≤n.factorization 5 := by
  apply UnitaryQuinarySieve.new_example_exponent h hs
  intro eq
  obtain ⟨_,_,_,even⟩ := (UnitaryFourthFree.wall_characterization n).mpr eq
  have odd := Nat.odd_iff.mp mo
  omega

theorem full_graph {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) (dd : d∣padicValNat 2 n) :
    FullGraph d (simple n) := by
  have base := graph h hs mo dd
  refine ⟨base,FourEightSupplier.twelve_primes h hs (fun p pm dv => (base.noThree pm dv).elim) ?_ ?_⟩
  · have := odd_exponent_lower_bound h hs mo;omega
  · have := large_quinary_exponent h hs mo;omega

theorem odd_binary_forces_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) :
    4∣n.factorization 5 := by
  have six := even_iff_two_dvd.mp (odd_core h hs mo).even
  by_contra miss
  have two : n.factorization 5%4=2 := by omega
  have absent := FiveLeafProduct.no_103_when_five_two_mod_four h hs two
  have G := full_graph h hs mo (dvd_refl _)
  exact absent (G.fixed 103 (by decide))

theorem classes_at_prime_index {n r q k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (qp : q.Prime) (rp : r.Prime) (large : 1500<r) (dd : r∣padicValNat 2 n)
    (ne : q≠3) (form : q=6*k*r+1) (seed : q∣2^r+1) : q%24=1 ∨ q%120=19 := by
  let : Fact q.Prime := ⟨qp⟩
  have nd : ¬r∣2 := fun dv => by have := Nat.le_of_dvd (by decide : 0<2) dv;omega
  have ev := congrArg (fun f : (ZMod q)[X] => f.eval 2) (cyclotomic_expand_eq_cyclotomic_mul (n:=2) rp nd (ZMod q))
  simp only [expand_eval,eval_mul,cyclotomic_two,eval_add,eval_X,eval_one] at ev
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at z
  have three : (3:ZMod q)≠0 := fun eq => ne ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using eq)))
  have prod : (block r:ZMod q)*(3:ZMod q)=0 := by
    rw [block_cast]
    linear_combination z-ev
  have qb : q∣block r := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp prod).resolve_right three)
  rcases ((odd_core h hs mo).classes rp.one_lt dd qp qb).2 with good|other
  · have eq : q=3*(2*k*r)+1 := form.trans (by ring)
    have th : q%3=1 := by omega
    have bounds : ∀ p : Fin 24, p.val%8=1 → p.val%3=1 → p.val=1 := by decide
    exact Or.inl (bounds ⟨q%24,Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mod_of_dvd q (by decide : 8∣24)] using good)
      (by simpa only [Nat.mod_mod_of_dvd q (by decide : 3∣24)] using th))
  · exact Or.inr other.1
end OddBinaryIndices
