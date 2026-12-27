import AlchemillaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem alc_large {P X Y J : ℕ} (pos : 0 < P)
    (ub : ∀ i ∈ Icc 1 J, alcU P X i ≤ J^2) : (alcBig P X Y J).card ≤ J := by
  have info (z : ℕ × ℕ) (hz : z ∈ alcBig P X Y J) :
      (z.1 ∈ Icc 1 J ∧ z.2 ∈ Icc 1 J) ∧
      ∃ p : ℕ, p.Prime ∧ J < p ∧ ¬p ∣ 8*P ∧ p ∣ alcU P X z.1 ∧ p ∣ alcV P Y z.2 := by
    simpa only [alcBig, Finset.mem_filter, Finset.mem_product] using hz
  have inject : Set.InjOn Prod.fst (alcBig P X Y J : Set (ℕ × ℕ)) := by
    intro a ha b hb hfst
    obtain ⟨⟨ai, aj⟩, p, pp, pj, pn, pu, pv⟩ := info a ha
    obtain ⟨⟨_, bj⟩, q, qp, qj, _, qu, qv⟩ := info b hb
    have same : p = q := by
      by_contra ne
      have qu' : q ∣ alcU P X a.1 := by rwa [hfst]
      have hdvd : p*q ∣ alcU P X a.1 :=
        ((Nat.coprime_primes pp qp).2 ne).mul_dvd_of_dvd_of_dvd pu qu'
      have aiPos : 0 < a.1 := (Finset.mem_Icc.mp ai).1
      have upos : 0 < alcU P X a.1 := by
        unfold alcU
        positivity
      have bound : p*q ≤ J^2 := (Nat.le_of_dvd upos hdvd).trans (ub a.1 ai)
      have strict : J^2 < p*q := by
        rw [pow_two]
        exact (Nat.mul_le_mul_right J pj.le).trans_lt (Nat.mul_lt_mul_of_pos_left qj pp.pos)
      exact strict.not_ge bound
    subst q
    have both : a.2 ≡ b.2 [MOD p] := alc_v_eq pp pn pv qv
    exact Prod.ext hfst (both.eq_of_lt_of_lt ((Finset.mem_Icc.mp aj).2.trans_lt pj)
      ((Finset.mem_Icc.mp bj).2.trans_lt pj))
  calc
    (alcBig P X Y J).card ≤ (Icc 1 J).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun z hz ↦ (info z hz).1.1) inject
    _ = J := by simp [Nat.card_Icc]

#print axioms alc_large

end FiveSeedForest
