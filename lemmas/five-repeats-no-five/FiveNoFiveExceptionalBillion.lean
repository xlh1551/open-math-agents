import FiveNoFiveExceptionalLayer
namespace FiveNoFive
open Finset
theorem eleven_billion_of_73453 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (special : 73453∣1+11^n.factorization 11) :
    (aboveBillion n S 11).Nonempty := by
  have tag := (exact_eleven_small D big h13 (by norm_num1 : Nat.Prime 73453) (by decide) (by decide)).mp special
  have half := (tag.2.resolve_left (by decide)).2
  let e := n.factorization 11
  let u := e/2
  have m : e%4=2 := tag.1
  have parity (v : ℕ) (hv : v%4=2) : Odd (v/2) ∧ v=2*(v/2) := by rw [Nat.odd_iff]; omega
  have od : Odd u := (parity e m).1
  have eq : e=2*u := (parity e m).2
  let Y : ℕ := 11^(12242:ℕ)+1
  have yd : Y∣1+11^e := by
    have h := OddFiveSeeds.odd_divisor_seed (b:=11^2) od half
    rw [←pow_mul,←pow_mul] at h
    rw [eq,Nat.add_comm 1]
    exact h
  have sq := (eleven_shift_squarefree D h13).squarefree_of_dvd yd
  have wm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  by_contra empty
  have parts : Y.primeFactors⊆(2*61*73453:ℕ).primeFactors := by
    intro q qm
    obtain ⟨qp,base,_⟩ := Nat.mem_primeFactors.mp qm
    by_cases q2 : q=2
    · subst q
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩
    have full := base.trans yd
    have qn := to_n qp q2 (full.trans (shift D (mem_of_repeated D wm)))
    have ns := fun qs => repeated_misses_support D (Or.inl h13) wm qs full
    have oq : q∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩,q2,ns⟩
    have cut : q≤billionThreshold := by by_contra! hi;exact empty ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨oq,hi⟩,full⟩⟩
    rcases exceptional_layer_prime D big h13 oq cut base full with rfl|rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨qp,by decide,by decide⟩
  have dv := (Nat.prod_primeFactors_dvd_iff (by decide : (2*61*73453:ℕ)≠0)).mpr parts
  rw [Nat.prod_primeFactors_of_squarefree sq] at dv
  have ub := Nat.le_of_dvd (by decide : 0<2*61*73453) dv
  have lb := Nat.pow_le_pow_right (by decide : 0<11) (by decide : 10≤12242)
  have large : 2*61*73453 < 11^12242 := lt_of_lt_of_le (by decide : 2*61*73453<11^10) lb
  have small (v b : ℕ) (h : v+1≤b) : v≤b := le_trans (Nat.le_succ v) h
  exact large.not_ge (small (11^(12242:ℕ)) (2*61*73453) ub)
end FiveNoFive
#print axioms FiveNoFive.exceptional_layer_prime
#print axioms FiveNoFive.eleven_billion_of_73453
