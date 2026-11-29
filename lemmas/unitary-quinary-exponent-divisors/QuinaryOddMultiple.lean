import QuinaryTenExponents
namespace UnitaryQuinarySieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

theorem rem_of_odd_factor {d e k : ℕ} (pos : 0<d) (eqn : e=d*k) (odd : Odd k) : e%(2*d)=d := by
  obtain ⟨u,hu⟩ := odd
  rw [eqn,hu,show d*(2*u+1)=d+(2*d)*u by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem compose_odd_multiple {e d q : ℕ} (pos : 0<q)
    (big : e%(2*d)=d) (small : d%(2*q)=q) : e%(2*q)=q := by
  have eqn {a b : ℕ} (h : a%(2*b)=b) : a=b*(2*(a/(2*b))+1) := by
    have eq := Nat.div_add_mod a (2*b)
    rw [h] at eq
    linarith only [eq]
  have bigE := eqn big
  have smallE := eqn small
  let u := 2*(e/(2*d))+1
  let v := 2*(d/(2*q))+1
  have E1 : e=d*u := bigE
  have E2 : d=q*v := smallE
  apply rem_of_odd_factor (k:=v*u) pos
  · calc e = d*u := E1
         _ = q*(v*u) := by rw [E2,mul_assoc]
  · exact (show Odd v from ⟨_,rfl⟩).mul (show Odd u from ⟨_,rfl⟩)

/-- Every odd-multiple divisor of the exponent inherits the same sieve. -/
theorem divide_exponent {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (lo : 2≤d) (hi : d≤1100) (hit : n.factorization 5%(2*d)=d) :
    d=2 ∨ d=4 ∨ d∈residualExponents := by
  obtain ⟨hp,_,E⟩ := setup h hs
  have transfer {q : ℕ} (qpos : 0<q) (bad : n.factorization 5%(2*q)≠q) :
      d%(2*q)≠q := fun sm => bad (compose_odd_multiple qpos hit sm)
  have cand : candidate d=true := by
    simp only [candidate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨lo,?_⟩,?_⟩,?_⟩,?_⟩
    · by_cases od : d%2=1
      · exact Or.inr (odd_divisor_mod_six hp E od (one_add_pow_dvd_of_odd_mul hit))
      · exact Or.inl od
    · intro q mem
      have small := List.mem_range.mp mem
      by_cases low : q<3
      · exact Or.inl low
      by_cases four : q=4
      · exact Or.inr (Or.inl four)
      · exact Or.inr (Or.inr (transfer (by omega) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.esieve hp E q (by omega) (by omega) four)))
    · intro r mem
      have allpos : witnesses.all (fun r => decide (0<r.1))=true := by decide +kernel
      exact transfer (of_decide_eq_true (List.all_eq_true.mp allpos r mem)) (table_obstruction hp E mem)
    · intro q mem
      have allpos : ([332,409,422,446,524,541,542] : List ℕ).all (fun q => decide (0<q))=true := by decide
      exact transfer (of_decide_eq_true (List.all_eq_true.mp allpos q mem)) (graph_list hp E q mem)
  have ext : ([604, 619, 626, 674, 691, 718, 727, 734, 739, 757, 766, 862, 908, 919, 922, 932, 1006, 1009, 1018, 1039, 1042, 1046, 1084] : List ℕ).all (fun q => decide (d%(2*q)≠q))=true := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro q mem
    have pos : ([604, 619, 626, 674, 691, 718, 727, 734, 739, 757, 766, 862, 908, 919, 922, 932, 1006, 1009, 1018, 1039, 1042, 1046, 1084] : List ℕ).all (fun t => decide (0<t))=true := by decide
    exact transfer (of_decide_eq_true (List.all_eq_true.mp pos q mem)) (Tail.graph_list hp E q mem)
  have checked : ∀ i : Fin 1101, (i.val∈survivingExponents) →
      ([604, 619, 626, 674, 691, 718, 727, 734, 739, 757, 766, 862, 908, 919, 922, 932, 1006, 1009, 1018, 1039, 1042, 1046, 1084] : List ℕ).all (fun q => decide (i.val%(2*q)≠q))=true →
      i.val=2 ∨ i.val=4 ∨ i.val∈residualExponents := by decide +kernel
  exact checked ⟨d,by omega⟩ (table_classification ⟨d,by omega⟩ cand) ext

theorem scaled_prime {n A t p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (E : n.factorization 5=A*t) (odd : Odd t) (pp : p.Prime) (pd : p∣t)
    (pos : 0<A) (small : A*p≤1100) : A*p=2 ∨ A*p=4 ∨ A*p∈residualExponents := by
  obtain ⟨u,hu⟩ := pd
  have ud : u∣t := ⟨p,hu.trans (Nat.mul_comm _ _)⟩
  have eq : n.factorization 5=(A*p)*u := by rw [E,hu,mul_assoc]
  have lo : 2≤A*p := pp.two_le.trans (Nat.le_mul_of_pos_left p pos)
  exact divide_exponent h hs lo small (rem_of_odd_factor (by omega) eq (odd.of_dvd_nat ud))

end UnitaryQuinarySieve
