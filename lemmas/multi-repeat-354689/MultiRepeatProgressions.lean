import MultiRepeatSquarefree
namespace MultiRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

private theorem embed {n b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (src : b∈n.primeFactors) :
    oddTwos (b^(n.factorization b)+1) ⊆ S.filter (fun q => q%3=2) := by
  intro q mem
  obtain ⟨⟨q2,f⟩,q3⟩ := (Finset.mem_filter.mp mem).imp_left Finset.mem_erase.mp
  have inN := source_mem h src (Nat.prime_of_mem_primeFactors f) q2 (Nat.dvd_of_mem_primeFactors f)
  exact Finset.mem_filter.mpr ⟨repeated h hS ev inN q2 q3,q3⟩

/-- A squarefree odd multiplier gives an entire progression of binary exponents
with just one factor of 17 and arbitrarily many forced repeated prime divisors. -/
theorem binary_progressions (N : ℕ) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ m.primeFactors.card=N+1 ∧ 17∣m ∧ ∀ t : ℕ,
      let a := 4*m*(34*t+1)
      a%8=4 ∧ padicValNat 17 a=1 ∧ N+2≤(oddTwos (2^a+1)).card := by
  have ord : orderOf (4:ZMod 17)=4 := by
    simpa using order_at_half (b:=4) (s:=1) (by norm_num : Nat.Prime 17) (by decide) (by decide)
  obtain ⟨m,om,sf,mc,base,allv⟩ := many_repeated_classes (b:=4) (E:=2) (p:=17) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) ord (N+1)
  have md := base (Nat.succ_pos _)
  have mp : 0<m := by have := Nat.odd_iff.mp om;omega
  have pp : Nat.Prime 17 := by norm_num
  have lo := pp.factorization_pos_of_dvd mp.ne' md
  have hi := (Nat.squarefree_iff_factorization_le_one mp.ne').mp sf 17
  have mv : m.factorization 17=1 := by omega
  refine ⟨m,om,sf,mc,md,?_⟩
  intro t
  let v := 34*t+1
  have ov : Odd v := Nat.odd_iff.mpr (by dsimp [v];omega)
  have vp : 0<v := Nat.succ_pos _
  have vn : ¬17∣v := by dsimp [v];omega
  have four : (4*m*(34*t+1))%8=4 := by
    have oo := Nat.odd_iff.mp (om.mul ov)
    change (4*m*v)%8=4
    rw [Nat.mul_assoc]
    omega
  have fv : (4*m*v).factorization 17=1 := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) mp.ne') vp.ne',Finsupp.add_apply,
      Nat.factorization_mul (by decide) mp.ne',Finsupp.add_apply,mv,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬17∣4),Nat.factorization_eq_zero_of_not_dvd vn]
  have count := allv v ov
  have eq : 4^(2*(m*v))=2^(4*m*v) := by
    calc (4:ℕ)^(2*(m*v)) = (2^2)^(2*(m*v)) := rfl
         _ = 2^(4*m*v) := by rw [←pow_mul];congr 1;ring
  rw [eq] at count
  exact ⟨four,(Nat.factorization_def _ pp) ▸ fv,count⟩

theorem binary_required (N : ℕ) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ 17∣m ∧ ∀ (n t : ℕ) (S : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) →
      (∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0) →
      padicValNat 2 n=4*m*(34*t+1) →
      padicValNat 17 (padicValNat 2 n)=1 ∧ N+2≤(S.filter (fun q => q%3=2)).card := by
  obtain ⟨m,om,sf,_,base,allT⟩ := binary_progressions N
  refine ⟨m,om,sf,base,?_⟩
  intro n t S h hS ev e
  obtain ⟨_,val,count⟩ := allT t
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have sub := Finset.card_le_card (embed h hS ev two)
  rw [Nat.factorization_def _ Nat.prime_two,e] at sub
  exact ⟨e ▸ val,count.trans sub⟩

theorem component_required {s p : ℕ} (c : (s,p)∈certificates) (N : ℕ) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ m.primeFactors.card=N ∧ ∀ (n v : ℕ) (S : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) →
      (∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0) →
      354689∈n.primeFactors → Odd v → n.factorization 354689=2^s*(m*v) →
      N+1≤(S.filter (fun q => q%3=2)).card := by
  obtain ⟨hs,pp,p2,p3,dv,_⟩ := certify c
  have ord := order_at_half pp p2 dv
  rw [pow_succ'] at ord
  have f : 4∣2*2^s := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    exact ⟨2^k,by rw [pow_succ];ring⟩
  obtain ⟨m,om,sf,mc,_,allv⟩ := many_repeated_classes (by decide : 4≤354689) (Nat.two_pow_pos _) f pp p2 p3 ord N
  refine ⟨m,om,sf,mc,?_⟩
  intro n v S h hS ev src ov ex
  have count := allv v ov
  rw [←ex] at count
  exact count.trans (Finset.card_le_card (embed h hS ev src))

#print axioms binary_progressions
#print axioms binary_required
#print axioms component_required
end MultiRepeat
