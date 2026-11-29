import FiveNoFiveTenForced
import FiveSparseKeyTree
namespace FiveBothPool
open FiveNoFive Finset FiveSparseKeys
def spent (r : ℕ) := [3,7,13,31,37].contains r
private theorem three_residue {p : ℕ} (nd : ¬3∣p) (h : p%3≠2) : p%3=1 := by omega

private theorem miss_three {p : ℕ} (h : p%3=1) : ¬3∣p+1 := by omega

private theorem half_pos {p : ℕ} (hp : 2≤p) : 0<(p+1)/2 := by omega
private theorem child_lt {p r : ℕ} (hp : 2≤p) (hr : r≤(p+1)/2) : r<p := by omega

theorem encloseAbstract {U : ℕ → Prop} {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (forced : ∀j∈([3,13,61,73,103]:List ℕ), U j)
    (advance : ∀ p∈ordinary n S, p≤1000000000 → p%3=1 →
      (∀r, r.Prime → r∣((p+1)/2) → r∈([2,11,17,19,41,53,79]:List ℕ) ∨ (U r ∧ spent r=false)) → U p)
    (p : ℕ) (pm : p∈ordinary n S) (cap : p≤1000000000) : U p := by
  obtain ⟨_,_,_,d61,_,d73,d103,_,_,_⟩ := ten_forced D big h13
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_contra missing
    have exc {j : ℕ} (ok : j∈([3,13,61,73,103]:List ℕ)) : p≠j := fun eq => missing (eq ▸ forced j ok)
    obtain ⟨pn,p2,ps⟩ := mem_filter.mp pm
    have pp := Nat.prime_of_mem_primeFactors pn
    have pd := Nat.dvd_of_mem_primeFactors pn
    have simpleP := simple D pp p2 pd ps
    have res : p%3=1 := by
      have h := D.simpleResidue p pn p2 simpleP
      have nd : ¬3∣p := fun dv => exc (j:=3) (by decide +kernel) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dv).symm
      exact three_residue nd h
    apply missing
    apply advance p pm cap res
    intro r rp dv
    by_cases b : r∈([2,11,17,19,41,53,79]:List ℕ)
    · exact Or.inl b
    apply Or.inr
    have n2 : r≠2 := by intro eq;subst r;exact b (by decide)
    have pdv : r∣p+1 := dv.trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp (pp.odd_of_ne_two p2).add_one))
    have sh : r∣1+p^n.factorization p := by simpa only [simpleP,pow_one,add_comm] using pdv
    have rs : r∉S := by
      intro sm
      apply b
      rcases D.shape with h|h <;> rw [h] at sm <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] at sm <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false] <;> tauto
    have unspent : spent r=false := by
      apply Bool.eq_false_iff.mpr
      intro used
      change ([3,7,13,31,37]:List ℕ).contains r=true at used
      have list := List.contains_iff_mem.mp used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at list
      rcases list with rfl|rfl|rfl|rfl|rfl
      · exact miss_three res pdv
      · exact exc (j:=13) (by decide +kernel) (unique_parent_of_seven D h13 pn sh)
      · exact exc (j:=103) (by decide +kernel) (unique_parent_of_13 D d103 pn sh)
      · exact exc (j:=61) (by decide +kernel) (unique_parent_of_31 D d61 pn sh)
      · exact exc (j:=73) (by decide +kernel) (unique_parent_of_37 D d73 pn sh)
    have rn := ordinary_successor D pp p2 ps pd rp n2 pdv
    have rmem : r∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,D.perfect.2.ne'⟩,n2,rs⟩
    have upper := Nat.le_of_dvd (half_pos pp.two_le) dv
    have rlt := child_lt pp.two_le upper
    have rh := ih r rlt rmem (rlt.le.trans cap)
    exact ⟨rh,unspent⟩

end FiveBothPool
#print axioms FiveBothPool.encloseAbstract
