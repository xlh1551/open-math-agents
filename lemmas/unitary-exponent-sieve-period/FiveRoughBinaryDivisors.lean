import FiveSupplierConsequences
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

namespace FiveLeafProduct

/-- A prime 5 modulo 24 forces a bad quarter index for the binary exponent. -/
theorem quarter_obstruction {p : ℕ} (hp : p.Prime) (res : p%24=5) :
    p∣2^(2*((p-1)/4))+1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p)≠0 := by
    change ((2:ℕ) : ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro d;have := Nat.le_of_dvd (by decide : 0<2) d;omega
  have nonsquare : ¬IsSquare (2:ZMod p) := by
    rw [FiniteField.isSquare_two_iff,ZMod.card]
    omega
  have neg := (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left
    (fun one => nonsquare ((ZMod.euler_criterion p nz).mpr one))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [show 2*((p-1)/4)=p/2 by omega,neg]
  ring

private theorem odd_product (s : Finset ℕ) (h : ∀ x∈s, Odd x) : Odd (∏ x∈s,x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s an ih =>
    rw [Finset.prod_insert an]
    exact (h a (Finset.mem_insert_self ..)).mul (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- No finite list of small divisors captures all these obstructions. The
prime construction also makes the excluded quarter indices arbitrarily large. -/
theorem arbitrarily_rough_binary_divisors (B N : ℕ) :
    ∃ d>N, Odd d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧
      ∃ q>5, q.Prime ∧ q%24=5 ∧ q∣2^(2*d)+1 := by
  classical
  let S := (Finset.range (B+1)).filter (fun j => Odd j)
  let M := ∏ j∈S,j
  have oddM : Odd M := odd_product S (fun j jm => (Finset.mem_filter.mp jm).2)
  have m2 := Nat.odd_iff.mp oddM
  have mpos : 0<M := by omega
  let u := 6*M^2
  have upos : 0<u := by dsimp [u];positivity
  have c0 : (u-1).Coprime u := by
    conv_rhs => rw [←Nat.sub_add_cancel upos]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have oddU : Odd (u-1) := Nat.odd_iff.mpr (by dsimp [u];omega)
  have c2 : (u-1).Coprime 2 := Nat.coprime_two_right.mpr oddU
  have cop : (u-1).Coprime (4*u) := by
    apply Nat.Coprime.mul_right _ c0
    simpa using c2.pow_right 2
  obtain ⟨q,large,qp,prog⟩ := Nat.forall_exists_prime_gt_and_modEq (4*N+9) (by positivity : 4*u≠0) cop
  have qr := prog.add_right 1
  rw [Nat.sub_add_cancel upos] at qr
  have ud : u∣q+1 := by
    have red := qr.of_dvd (dvd_mul_left u 4)
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [Nat.ModEq] using red
  have us : u%24=6 := by
    obtain ⟨k,hk⟩ := oddM
    have e : u=24*(k*k+k)+6 := by dsimp [u];rw [hk];ring
    omega
  have dm : 24∣4*u := by change 24∣4*(6*M^2);exact ⟨M^2,by ring⟩
  have qm := qr.of_dvd dm
  change (q+1)%24=u%24 at qm
  rw [us] at qm
  have res : q%24=5 := by omega
  let d := (q-1)/4
  have eq : q=4*d+1 := by dsimp [d];omega
  have oddD : Odd d := Nat.odd_iff.mpr (by dsimp [d];omega)
  refine ⟨d,by omega,oddD,?_,q,by omega,qp,res,quarter_obstruction qp res⟩
  intro s lo hi sd
  have sm : s∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),oddD.of_dvd_nat sd⟩
  have sM : s∣M := Finset.dvd_prod_of_mem (fun j : ℕ => j) sm
  have su : s∣u := sM.trans ((dvd_pow_self M (by decide : 2≠0)).trans (dvd_mul_left (M^2) 6))
  have plus := su.trans ud
  have fourD := sd.trans (dvd_mul_left d 4)
  have twice : s∣2 := (Nat.dvd_add_right fourD).mp (show s∣4*d+2 by simpa only [eq,Nat.add_assoc] using plus)
  have sb := Nat.le_of_dvd (by decide : 0<2) twice
  have od := Nat.odd_iff.mp (oddD.of_dvd_nat sd)
  omega

theorem unbounded_excluded_binary_divisors (B N : ℕ) :
    ∃ d>N, Odd d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) →
        n.factorization 5%4=2 → 16≤padicValNat 2 n → 16≤n.factorization 5 → ¬d∣padicValNat 2 n := by
  obtain ⟨d,large,odd,rough,q,gt,qp,res,div⟩ := arbitrarily_rough_binary_divisors B N
  exact ⟨d,large,odd,rough,fun _ h hs re big le =>
    binary_divisor_obstruction h hs re big le odd qp (by omega) (by omega) (by omega) div⟩

end FiveLeafProduct
