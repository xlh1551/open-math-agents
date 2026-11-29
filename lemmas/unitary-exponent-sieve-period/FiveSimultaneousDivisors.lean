import FiveRoughBinaryDivisors
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace FiveLeafProduct

private theorem binomial_lift {b m d : ℕ} (mr : m%4=2) (doff : Odd d) (dm : d∣m) :
    b^(2*d)+1∣b^m+1 := by
  obtain ⟨k,rfl⟩ := dm
  have od := Nat.odd_iff.mp doff
  have md := Nat.mul_mod d k 4
  have kr : k%4=2 := by
    have dr : d%4=1 ∨ d%4=3 := by omega
    rcases dr with d1|d3
    · rw [d1] at md;omega
    · rw [d3] at md;omega
  have eq : d*k=(2*d)*(2*(k/4)+1) := calc
    d*k = d*(4*(k/4)+2) := congrArg (d*·) (by omega)
    _ = _ := by ring
  conv_rhs => rw [eq,pow_mul]
  simpa only [one_pow] using (show Odd (2*(k/4)+1) from ⟨k/4,rfl⟩).nat_add_dvd_pow_add_pow (b^(2*d)) 1

private theorem at_five {p : ℕ} (hp : p.Prime) (pr : p%120=77) :
    p∣5^(2*((p-1)/4))+1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have nz : (5 : ZMod p)≠0 := by
    change ((5:ℕ) : ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro dv;have := Nat.le_of_dvd (by decide : 0<5) dv;omega
  have mod5 : (p:ZMod 5)=2 := by rw [←ZMod.natCast_mod p 5,show p%5=2 by omega];rfl
  have nonsq : ¬IsSquare (5:ZMod p) := by
    change ¬IsSquare ((5:ℕ):ZMod p)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) (by decide : 5≠2),mod5]
    intro sq
    obtain ⟨u,hu⟩ := sq
    exact (by decide : ∀ v : ZMod 5, (2 : ZMod 5)≠v*v) u hu
  have neg := (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left
    (fun one => nonsq ((ZMod.euler_criterion p nz).mpr one))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [show 2*((p-1)/4)=p/2 by omega,neg];ring

private theorem cop_cong {a b m : ℕ} (ab : a≡b [MOD m]) (co : b.Coprime m) : a.Coprime m := by
  change a.gcd m=1
  calc
    _ = m.gcd a := Nat.gcd_comm ..
    _ = (a%m).gcd m := Nat.gcd_rec ..
    _ = (b%m).gcd m := congrArg (fun t : ℕ => t.gcd m) ab
    _ = m.gcd b := (Nat.gcd_rec ..).symm
    _ = 1 := co.symm

/-- A single prime of residue 77 modulo 120 witnesses an obstruction for both
bases, with a quarter-index avoiding any prescribed set of small factors. -/
theorem simultaneous_rough_witnesses (B N : ℕ) :
    ∃ d>N, Odd d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧
      ∃ p>5, p.Prime ∧ p%120=77 ∧ p=4*d+1 ∧ p∣2^(2*d)+1 ∧ p∣5^(2*d)+1 := by
  classical
  let S := (Finset.range (B+1)).filter (fun j => j.Prime ∧ 5<j)
  let M := ∏ j∈S,j
  have positive : 0<M := Finset.prod_pos (fun i im => (Finset.mem_filter.mp im).2.1.pos)
  have co : Nat.Coprime 120 M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p ps
    obtain ⟨pr,pl⟩ := (Finset.mem_filter.mp ps).2
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    rw [show 120=2^3*3*5 by decide]
    intro dv
    rcases pr.dvd_mul.mp dv with small|small
    · rcases pr.dvd_mul.mp small with two|three
      · have := Nat.le_of_dvd (by decide : 0<2) (pr.dvd_of_dvd_pow two);omega
      · have := Nat.le_of_dvd (by decide : 0<3) three;omega
    · have := Nat.le_of_dvd (by decide : 0<5) small;omega
  obtain ⟨a,a0,a1⟩ := Nat.chineseRemainder co 77 (M-1)
  have ca := cop_cong a0 (by decide : Nat.Coprime 77 120)
  have prev : (M-1).Coprime M := by
    conv_rhs => rw [←Nat.sub_add_cancel positive]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have cM := cop_cong a1 prev
  obtain ⟨p,large,pr,hp⟩ := Nat.forall_exists_prime_gt_and_modEq (4*N+120)
    (by positivity : 120*M≠0) (ca.mul_right cM)
  have p0 : p%120=77 := (hp.of_dvd (dvd_mul_right 120 M)).trans a0
  have pM := ((hp.of_dvd (dvd_mul_left M 120)).trans a1).add_right 1
  rw [Nat.sub_add_cancel positive] at pM
  have plus : M∣p+1 := Nat.modEq_zero_iff_dvd.mp (by simpa [Nat.ModEq] using pM)
  let d := (p-1)/4
  have peq : p=4*d+1 := by dsimp [d];omega
  have odd : Odd d := Nat.odd_iff.mpr (by dsimp [d];omega)
  refine ⟨d,by omega,odd,?_,p,by omega,pr,p0,peq,quarter_obstruction pr (by omega),at_five pr p0⟩
  intro s lo hi sd
  let r := s.minFac
  have rp : Nat.Prime r := Nat.minFac_prime (by omega)
  have rs : r∣s := Nat.minFac_dvd s
  have rd := rs.trans sd
  have rl := rp.two_le
  have rh := (Nat.le_of_dvd (by omega : 0<s) rs).trans hi
  have big : 5<r := by
    by_contra! sml
    have rr : r=2 ∨ r=3 ∨ r=5 := by
      have n4 : r≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ rp)
      omega
    rcases rr with h|h|h <;> rw [h] at rd <;> omega
  have mem : r∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rp,big⟩
  have rM : r∣M := Finset.dvd_prod_of_mem (fun j : ℕ => j) mem
  have r4 := rd.trans (dvd_mul_left d 4)
  have two : r∣2 := (Nat.dvd_add_right r4).mp (show r∣4*d+2 by simpa only [peq,Nat.add_assoc] using rM.trans plus)
  have := Nat.le_of_dvd (by decide : 0<2) two
  omega

theorem simultaneous_exponent_obstructions (B N : ℕ) :
    ∃ d>N, Odd d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) →
        n.factorization 5%4=2 → 16≤padicValNat 2 n → 16≤n.factorization 5 →
          ¬d∣padicValNat 2 n ∧ ¬d∣n.factorization 5 := by
  obtain ⟨d,dl,odd,rough,p,pl,pp,pr,_,two,five⟩ := simultaneous_rough_witnesses B N
  refine ⟨d,dl,odd,rough,?_⟩
  intro n h hs re big large
  refine ⟨binary_divisor_obstruction h hs re big large odd pp (by omega) (by omega) (by omega) two,?_⟩
  intro de
  have color := seed_primes_one_mod_twelve h hs re big large pp (by omega) (by omega)
    (Or.inr (five.trans (binomial_lift re odd de)))
  omega

end FiveLeafProduct
