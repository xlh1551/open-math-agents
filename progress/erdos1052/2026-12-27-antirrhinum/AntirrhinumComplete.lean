import AntirrhinumScale
import AntirrhinumTransfer
import AntirrhinumRelative

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open FiveNoFive

-- Count the union over all witnesses n. There is no size cutoff on n.
noncomputable def atrIndices (H : ℕ) : Finset ℕ :=
  (range (H+1)).filter fun t => ∃ (n : ℕ) (S : Finset ℕ) (q : ℕ),
    Data n S ∧ t∣padicValNat 2 n ∧ q.Prime ∧ 2^t+1=3*q

noncomputable def atrExponents (H : ℕ) : Finset ℕ :=
  (range (H+1)).filter fun e => ∃ (n : ℕ) (S : Finset ℕ) (q : ℕ),
    Data n S ∧ e=padicValNat 2 n ∧ q.Prime ∧ 2^e+1=3*q

theorem atr_include (H : ℕ) : atrExponents H ⊆ atrIndices H := by
  intro e he
  obtain ⟨le,n,S,q,D,eq,qp,single⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨le,n,S,q,D,dvd_of_eq eq,qp,single⟩

theorem atr_count : ∃ C : ℕ, 0<C ∧ ∀ H : ℕ, 15872≤Nat.log 2 H →
    (atrIndices H).card^2*(Nat.log 2 H)^3 ≤ C*H^2 := by
  obtain ⟨C,pos,uniform⟩ := atr_uniform
  refine ⟨C,pos,?_⟩
  intro H big
  apply uniform H big _ (filter_subset _ _)
  intro t ht large
  obtain ⟨_,n,S,q,D,dv,qp,eq⟩ := mem_filter.mp ht
  exact atr_transfer D large dv qp eq

theorem atr_sparse (k : ℕ) : ∃ H₀ : ℕ, ∀ H≥H₀,
    k*(atrIndices H).card < agrPi H := by
  obtain ⟨C,_,count⟩ := atr_count
  let L := 15872 + 16*C*(k+1)^2
  refine ⟨2^L,?_⟩
  intro H hH
  have lg : L≤Nat.log 2 H := Nat.le_log_of_pow_le Nat.one_lt_two hH
  have big : 2≤H := (show 2≤(2:ℕ)^L from
    (show 2=(2:ℕ)^1 by rfl).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold L;omega))).trans hH
  have l : 15872≤Nat.log 2 H := (Nat.le_add_right _ _).trans lg
  have cut : 16*C*(k+1)^2 ≤ Nat.log 2 H := (Nat.le_add_left _ _).trans lg
  have le := atr_relative big (count H l) cut
  have pos := agr_pi_pos big
  rw [add_mul,one_mul] at le
  by_cases zero : (atrIndices H).card=0
  · rw [zero,mul_zero];exact pos
  omega

theorem atr_exponents (k : ℕ) : ∃ H₀ : ℕ, ∀ H≥H₀,
    k*(atrExponents H).card < agrPi H := by
  obtain ⟨H₀,lt⟩ := atr_sparse k
  exact ⟨H₀,fun H hH => (Nat.mul_le_mul_left _ (card_le_card (atr_include H))).trans_lt (lt H hH)⟩

#print axioms atr_include
#print axioms atr_count
#print axioms atr_sparse
#print axioms atr_exponents

end FiveSeedForest
