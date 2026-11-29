import MultiRepeatBinaryRefinement
import MultiRepeatFivePrimes
namespace MultiRepeat
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

/- FactorDB supplied the two trial divisors of 354689^32+1; their primality
and the needed divisibilities are checked in Lean. The two binary-prime
successor paths are from @Pixelstorm44's #52347. -/
private theorem odd_component {n b q k v : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bm : b∈n.primeFactors) (qp : q.Prime) (q2 : q≠2) (dv : q∣b^k+1)
    (ex : n.factorization b=k*v) (ov : Odd v) : q∈n.primeFactors := by
  have lift := ov.nat_add_dvd_pow_add_pow (b^k) 1
  simp only [one_pow,←pow_mul,←ex] at lift
  exact source_mem h bm qp q2 (dv.trans lift)

private theorem simple_step {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bm : b∈n.primeFactors) (odd : Odd (n.factorization b)) (qp : q.Prime) (q2 : q≠2)
    (dv : q∣b+1) : q∈n.primeFactors :=
  odd_component (k:=1) h bm qp q2 (by simpa only [pow_one] using dv) (one_mul _).symm odd

private theorem in_or_odd {n b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (bm : b∈n.primeFactors) (b2 : b≠2) : b∈S ∨ Odd (n.factorization b) := by
  by_cases odd : Odd (n.factorization b)
  · exact Or.inr odd
  · obtain ⟨bp,bd,_⟩ := Nat.mem_primeFactors.mp bm
    have pos := bp.factorization_pos_of_dvd h.2.ne' bd
    have ne : n.factorization b≠1 := by intro eq;exact odd (eq ▸ (by decide : Odd 1))
    exact Or.inl ((hS b).2 ⟨bp,b2,(bp.pow_dvd_iff_le_factorization h.2.ne').2 (by omega)⟩)

private def pools (i : Fin 6) : Finset ℕ :=
  match i.val with
  | 0 => {17}
  | 1 => {354689}
  | 2 => {65648915359956289,419}
  | 3 => {213046137463591281601,107}
  | 4 => {2879347902817,455341,227671,149}
  | _ => {3161749,12647}

private theorem separate : ∀i j : Fin 6, i≠j → Disjoint (pools i) (pools j) := by decide +kernel

private theorem count_hits {S : Finset ℕ} (D : Finset (Fin 6))
    (hit : ∀ i∈D, ∃r∈pools i, r∈S) : D.card≤S.card := by
  classical
  let f (i : Fin 6) := if h : i∈D then (hit i h).choose else 0
  have spec (i : Fin 6) (h : i∈D) : f i∈pools i ∧ f i∈S := by
    rw [show f i=(hit i h).choose from dif_pos h]
    exact (hit i h).choose_spec
  apply Finset.card_le_card_of_injOn f (fun i hi => (spec i hi).2)
  intro i hi j hj eq
  by_contra ne
  exact Finset.disjoint_left.mp (separate i j ne) (spec i hi).1 (eq ▸ (spec j hj).1)

theorem level_five {n u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (bin : padicValNat 2 n%8=4) (d17 : 17∣padicValNat 2 n) (h17 : 17∈S) (b2 : 354689^2∣n)
    (ou : Odd u) (ex : n.factorization 354689=32*u) :
    5≤S.card ∧ (Odd (n.factorization 2879347902817) → 6≤S.card) := by
  classical
  let Hit (i : Fin 6) := ∃ r∈pools i,r∈S
  have bm := Nat.mem_primeFactors.mpr ⟨prime354689,(dvd_pow_self _ (by decide : 2≠0)).trans b2,h.2.ne'⟩
  have rep {p : ℕ} (pm : p∈n.primeFactors) (p2 : p≠2) (p3 : p%3=2) := repeated h hS ev pm p2 p3
  have h0 : Hit 0 := ⟨17,by decide,h17⟩
  have h1 : Hit 1 := ⟨354689,by decide,(hS _).2 ⟨prime354689,by decide,b2⟩⟩
  have am := odd_component h bm prime65648915359956289 (by decide) (by decide +kernel) ex ou
  have cm := odd_component h bm prime213046137463591281601 (by decide) (by decide +kernel) ex ou
  have h2 : Hit 2 := by
    rcases in_or_odd h hS am (by decide) with mem|odd
    · exact ⟨_,by decide,mem⟩
    · have sel := simple_step (q:=419) h am odd (by norm_num) (by decide) (by decide)
      exact ⟨419,by decide,rep sel (by decide) (by decide)⟩
  have h3 : Hit 3 := by
    rcases in_or_odd h hS cm (by decide) with mem|odd
    · exact ⟨_,by decide,mem⟩
    · have sel := simple_step (q:=107) h cm odd (by norm_num) (by decide) (by decide)
      exact ⟨107,by decide,rep sel (by decide) (by decide)⟩
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  obtain ⟨v,eq⟩ := (by decide : Nat.Coprime 4 17).mul_dvd_of_dvd_of_dvd (by omega : 4∣padicValNat 2 n) d17
  have eq' : n.factorization 2=68*v := (Nat.factorization_def n Nat.prime_two).trans eq
  have ov : Odd v := Nat.odd_iff.mpr (by omega)
  have big := odd_component h two prime2879347902817 (by decide) (by decide +kernel) eq' ov
  have h4 : Hit 4 := by
    rcases in_or_odd h hS big (by decide) with mem|odd
    · exact ⟨_,by decide,mem⟩
    have l := simple_step h big odd prime455341 (by decide) (by decide)
    rcases in_or_odd h hS l (by decide) with mem|lo
    · exact ⟨_,by decide,mem⟩
    have m := simple_step h l lo prime227671 (by decide) (by decide)
    rcases in_or_odd h hS m (by decide) with mem|mo
    · exact ⟨_,by decide,mem⟩
    have sm := simple_step (q:=149) h m mo (by norm_num) (by decide) (by decide)
    exact ⟨149,by decide,rep sm (by decide) (by decide)⟩
  have cases : ∀i : Fin 6, i≠5 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  have first (i : Fin 6) (hi : i≠5) : Hit i := by
    rcases cases i hi with rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  let D := (Finset.univ : Finset (Fin 6)).erase 5
  have bound := count_hits D (fun i hi => first i (Finset.mem_erase.mp hi).1)
  rw [show D.card=5 by decide] at bound
  refine ⟨bound,?_⟩
  intro odd
  have h5 : Hit 5 := by
    have r := simple_step h big odd prime3161749 (by decide) (by decide)
    rcases in_or_odd h hS r (by decide) with mem|ro
    · exact ⟨_,by decide,mem⟩
    have sm := simple_step (q:=12647) h r ro (by norm_num) (by decide) (by decide)
    exact ⟨12647,by decide,rep sm (by decide) (by decide)⟩
  have final := count_hits Finset.univ (fun i _ => by by_cases hi : i=5;exact hi ▸ h5;exact first i hi)
  simpa using final

#print axioms level_five
end MultiRepeat
