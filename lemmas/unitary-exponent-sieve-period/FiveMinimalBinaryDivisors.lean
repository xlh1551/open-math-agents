import FiveRoughBinaryDivisors

namespace FiveLeafProduct

def quarterBad (d : ℕ) : Prop := ∃ p>5, p.Prime ∧ p%24=5 ∧ p∣2^(2*d)+1

private theorem minus_one {p d : ℕ} :
    p∣2^(2*d)+1 ↔ ((2:ZMod p)^2)^d= -1 := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow_mul,eq_neg_iff_add_eq_zero]

/-- Minimal obstruction indices have a multiplicative-order certificate, and
all their prime divisors can exceed any prescribed bound. -/
theorem minimal_binary_divisors (B : ℕ) :
    ∃ d>max B 1, Odd d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧ quarterBad d ∧
      (∀ t : ℕ, t∣d → t<d → ¬quarterBad t) ∧
      (∀ p : ℕ, p>5 → p.Prime → p%24=5 → p∣2^(2*d)+1 → orderOf (2:ZMod p)=4*d) := by
  classical
  obtain ⟨D,Dlarge,Do,rough,q,ql,qp,qr,div⟩ := arbitrarily_rough_binary_divisors (max B 1) 1
  have ex : ∃ t : ℕ, t∣D ∧ quarterBad t := ⟨D,dvd_refl _,q,ql,qp,qr,div⟩
  let d := Nat.find ex
  obtain ⟨dd,ob⟩ := Nat.find_spec ex
  change d∣D at dd
  change quarterBad d at ob
  have pos := Nat.pos_of_dvd_of_pos dd (by omega : 0<D)
  have more : 1<d := by
    by_contra! le
    obtain ⟨p,pl,pp,_,dv⟩ := ob
    rw [show d=1 by omega] at dv
    have small := Nat.le_of_dvd (by decide : 0<2^(2*1)+1) dv
    omega
  have high : max B 1<d := by by_contra! low;exact rough d more low dd
  have minimal {t : ℕ} (td : t∣d) (lt : t<d) (bad : quarterBad t) : False :=
    Nat.find_min ex lt ⟨td.trans dd,bad⟩
  refine ⟨d,high,Do.of_dvd_nat dd,fun s lo hi sd => rough s lo (hi.trans (le_max_left ..)) (sd.trans dd),
    ob,fun _ td lt bad => minimal td lt bad,?_⟩
  intro p pl pp pr dv
  let : Fact p.Prime := ⟨pp⟩
  let x := (2:ZMod p)^2
  let o := orderOf x
  let u := o.gcd d
  have nz : p≠2 := by omega
  have two : orderOf (x^d)=2 := (CharP.orderOf_eq_two_iff p nz).mpr (minus_one.mp dv)
  rw [orderOf_pow' x pos.ne'] at two
  have ud : u∣d := Nat.gcd_dvd_right .. 
  have uo : u∣o := Nat.gcd_dvd_left ..
  have up := Nat.pos_of_dvd_of_pos ud pos
  have quot : o/u=2 := two
  have eq : o=2*u := by rw [←quot,Nat.div_mul_cancel uo]
  have uneg : x^u= -1 := (CharP.orderOf_eq_two_iff p nz).mp (by
    rw [orderOf_pow_of_dvd (x:=x) up.ne' uo];exact quot)
  have eu : u=d := by
    have ul := Nat.le_of_dvd pos ud
    by_contra bad
    exact minimal ud (by omega) ⟨p,pl,pp,pr,minus_one.mpr uneg⟩
  have ox : orderOf ((2:ZMod p)^2)=2*d := by simpa only [←eu] using eq
  let z := orderOf (2:ZMod p)
  let g := z.gcd 2
  have gz : g∣z := Nat.gcd_dvd_left ..
  have g2 : g∣2 := Nat.gcd_dvd_right ..
  have val : z/g=2*d := by simpa only [orderOf_pow' _ (by decide : 2≠0)] using ox
  have recover : z=2*d*g := by rw [←val,Nat.div_mul_cancel gz]
  have twoD : 2∣z := ⟨d*g,recover.trans (Nat.mul_assoc ..)⟩
  have geq : g=2 := Nat.gcd_eq_right twoD
  change z=4*d
  rw [recover,geq];ring

/-- Every residue class compatible with m ≡ 2 mod 4 has an entire excluded
subprogression, witnessed by one prime with exact order four times d. -/
theorem excluded_binary_subprogression (M a B : ℕ) (pos : 0<M) (re : a%4=2) :
    ∃ d>max B 1, (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧ (4*M).Coprime d ∧
      ∃ p x : ℕ, p.Prime ∧ 5<p ∧ p%24=5 ∧ orderOf (2:ZMod p)=4*d ∧
        ∀ j : ℕ, x+4*M*d*j ≡ a [MOD 4*M] ∧ (x+4*M*d*j)%4=2 ∧
          ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) →
            n.factorization 5%4=2 → 16≤padicValNat 2 n → 16≤n.factorization 5 →
            padicValNat 2 n≠x+4*M*d*j := by
  obtain ⟨d,big,odd,rough,⟨p,pl,pr,pm,dv⟩,_,ord⟩ := minimal_binary_divisors (max (4*M) B)
  have co : (4*M).Coprime d := by
    by_contra nc
    obtain ⟨q,qp,qm,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    exact rough q qp.two_le ((Nat.le_of_dvd (by positivity : 0<4*M) qm).trans (le_max_left ..)) qd
  obtain ⟨x,xa,xd⟩ := Nat.chineseRemainder co a 0
  have dx := Nat.modEq_zero_iff_dvd.mp xd
  refine ⟨d,by omega,fun s lo hi sd => rough s lo (hi.trans (le_max_right ..)) sd,co,
    p,x,pr,pl,pm,ord p pl pr pm dv,?_⟩
  intro j
  have dm : d∣4*M*d*j := dvd_mul_of_dvd_left (dvd_mul_left d (4*M)) j
  have mm : 4*M∣4*M*d*j := dvd_mul_of_dvd_left (dvd_mul_right (4*M) d) j
  have congr : x+4*M*d*j ≡ a [MOD 4*M] := by simpa only [Nat.add_zero] using xa.add (Nat.modEq_zero_iff_dvd.mpr mm)
  have mod4 := congr.of_dvd (dvd_mul_right 4 M)
  refine ⟨congr,(show (x+4*M*d*j)%4=a%4 from mod4).trans re,?_⟩
  intro n h hs rr bm be actual
  apply binary_divisor_obstruction h hs rr bm be odd pr (by omega) (by omega) (by omega) dv
  exact actual ▸ dvd_add dx dm

theorem no_finite_quarter_sieve (S : Finset ℕ) :
    ¬∀ d : ℕ, Odd d → (quarterBad d ↔ ∃ s∈S, s∣d) := by
  intro test
  obtain ⟨d,high,odd,rough,ob,_,_⟩ := minimal_binary_divisors (S.sup id)
  obtain ⟨s,sm,sd⟩ := (test d odd).mp ob
  have nz : s≠0 := by rintro rfl;simp at sd;omega
  have nonone : s≠1 := by
    rintro rfl
    obtain ⟨p,pl,_,_,dv⟩ := (test 1 (by decide)).mpr ⟨1,sm,dvd_refl _⟩
    have := Nat.le_of_dvd (by decide : 0<2^(2*1)+1) dv
    omega
  exact rough s (by omega) (Finset.le_sup (f:=id) sm) sd

end FiveLeafProduct
