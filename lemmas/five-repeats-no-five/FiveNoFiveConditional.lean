import FiveNoFiveExtraLevels
namespace FiveNoFive
open Finset
theorem seven_dvd {n : ℕ} {S : Finset ℕ} (D : Data n S) (h13 : 13∣n) : 7∣n :=
  ordinary_successor D (by norm_num1 : Nat.Prime 13) (by decide) (outside_actual D (by decide))
    h13 (by norm_num1) (by decide) (by decide)

theorem unique_parent_of_seven {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (h13 : 13∣n) (pm : p∈n.primeFactors)
    (contribution : 7∣1+p^n.factorization p) : p=13 := by
  by_contra ne
  have pn := h13
  have pr : Nat.Prime 13 := by norm_num1
  apply separated D pm (Nat.mem_primeFactors.mpr ⟨pr,pn,D.perfect.2.ne'⟩) ne
    (by norm_num1 : Nat.Prime 7) (by decide) (outside_actual D (by decide)) contribution
  rw [simple D pr (by decide) pn (outside_actual D (by decide))]
  decide

theorem exp17_512 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (h13 : 13∣n) (pm : 17∈S) : 512∣n.factorization 17 := by
  have d2 := exp17 D pm
  have d3 : 8∣n.factorization 17 := by
    by_contra no
    have ex : n.factorization 17=4*(n.factorization 17/4) := by omega
    have ou : Odd (n.factorization 17/4) := Nat.odd_iff.mpr (by omega)
    have pr : Nat.Prime 41761 := by norm_num1
    have pn := odd_layer D (mem_of_repeated D pm) pr (by decide) (by decide : 41761∣17^4+1) ex ou
    have eig := simple D pr (by decide) pn (outside_actual D (by decide))
    have eq := unique_parent_of_seven D h13 (Nat.mem_primeFactors.mpr ⟨pr,pn,D.perfect.2.ne'⟩)
      (show 7∣1+41761^n.factorization 41761 by rw [eig];decide)
    omega
  have d4 : 16∣n.factorization 17 := by
    by_contra no
    exact level17_3 D pm (n.factorization 17/8) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d5 : 32∣n.factorization 17 := by
    by_contra no
    exact level17_4 D pm (n.factorization 17/16) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d6 : 64∣n.factorization 17 := by
    by_contra no
    exact level17_5 D pm (n.factorization 17/32) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d7 : 128∣n.factorization 17 := by
    by_contra no
    exact level17_6 D pm (n.factorization 17/64) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d8 : 256∣n.factorization 17 := by
    by_contra no
    exact level17_7 D pm (n.factorization 17/128) (Nat.odd_iff.mpr (by omega)) (by omega)
  have d9 : 512∣n.factorization 17 := by
    by_contra no
    exact extra17_8 D pm (n.factorization 17/256) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact d9
end FiveNoFive
