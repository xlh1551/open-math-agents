import FigwortBlock

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W Z : ℤ} {S : Finset ℕ}

/-- A partition with m internal boundaries, with each period factor dividing W. -/
inductive FgChain (x : ℕ) (W : ℤ) : ℕ → ℕ → Prop where
  | first {L q : ℕ} (pos : 0<q) (per : CrocusPeriodic x 0 L q) (factor : (2:ℤ)^q-1∣W) :
      FgChain x W L 0
  | snoc {a v m q : ℕ} (past : FgChain x W a m) (step : 0<v)
      (pos : 0<q) (per : CrocusPeriodic x a v q) (factor : (2:ℤ)^q-1∣W) :
      FgChain x W (a+v) (m+1)

theorem fg_extend (chain : FgChain x W L m) (dvd : W∣Z) : FgChain x Z L m := by
  induction chain with
  | first pos per factor => exact .first pos per (factor.trans dvd)
  | snoc _ step pos per factor ih => exact .snoc ih step pos per (factor.trans dvd)

theorem fg_chain (pieces : XerPieces x L p S) :
    ∃ W : ℤ, ∃ m : ℕ, m≤S.card ∧ 1≤W ∧ W%2=1 ∧ |W|≤2^((m+1)*p) ∧ FgChain x W L m := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · let t := S.max' ne
      let a := min L t
      have ht : t ∈ S := max'_mem _ _
      have card : (S.erase t).card+1=S.card := card_erase_add_one ht
      have cut : XerPieces x a p (S.erase t) := by
        intro b v stop skip
        apply pieces b v (by unfold a at stop;omega)
        intro i hi
        by_cases eq : i=t
        · unfold a at stop;omega
        exact skip i (mem_erase.mpr ⟨eq,hi⟩)
      obtain ⟨W,m,mc,wp,odd,bound,chain⟩ := ih (S.erase t) (erase_ssubset ht) cut
      by_cases short : L≤t
      · rw [show a=L from min_eq_left short] at chain
        exact ⟨W,m,by omega,wp,odd,bound,chain⟩
      have eq : a=t := min_eq_right (by omega)
      obtain ⟨q,pos,low,per⟩ := pieces a (L-a) (by omega) (fun i hi =>
        Or.inl ((le_max' S i hi).trans_eq eq.symm))
      obtain ⟨qp,qo,qb,_⟩ := ac_bounds x pos
      let Q := (2:ℤ)^q-1
      refine ⟨W*Q,m+1,by omega,?_,?_,?_,?_⟩
      · exact one_le_mul_of_one_le_of_one_le wp qp
      · unfold Q
        rw [Int.mul_emod,odd,qo]
        decide
      · exact (crocus_prod bound qb).trans (crocus_pow (by rw [add_mul (m+1),one_mul];omega))
      have more := FgChain.snoc (fg_extend chain (dvd_mul_right W Q)) (by omega : 0<L-a)
        pos per (dvd_mul_left Q W)
      rwa [show a+(L-a)=L by omega] at more
    obtain ⟨q,pos,low,per⟩ := pieces 0 L (by omega) (fun i hi => False.elim (ne ⟨i,hi⟩))
    obtain ⟨qp,qo,qb,_⟩ := ac_bounds x pos
    exact ⟨_,0,Nat.zero_le _,qp,qo,qb.trans (crocus_pow (by simpa using low)),
      .first pos per (dvd_refl _)⟩

#print axioms fg_extend
#print axioms fg_chain

end FiveSeedForest
