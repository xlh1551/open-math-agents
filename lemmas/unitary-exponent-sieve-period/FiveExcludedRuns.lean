import FiveMinimalBinaryDivisors

namespace FiveLeafProduct

/-- For any requested length there is a whole progression of starting points
at which that many consecutive members of the original progression fail.
Every witnessing divisor can avoid all preassigned small factors. -/
theorem excluded_binary_runs (M a B : ℕ) (mp : 0<M) (ar : a%4=2) (L : ℕ) :
    ∃ P x : ℕ, 0<P ∧ 4*M∣P ∧ x≡a [MOD 4*M] ∧
      ∀ y : ℕ, y≡x [MOD P] → y%4=2 ∧ ∀ i<L,
        ∃ d>max B 1, d∣y+4*M*i ∧ Odd d ∧ (∀ s : ℕ, 2≤s → s≤B → ¬s∣d) ∧ quarterBad d := by
  induction L with
  | zero =>
    refine ⟨4*M,a,by positivity,dvd_refl _,Nat.ModEq.refl _,?_⟩
    intro y yh
    exact ⟨((show y%4=a%4 from yh.of_dvd (dvd_mul_right 4 M))).trans ar,by omega⟩
  | succ k ih =>
    obtain ⟨P,x,pos,base,xa,previous⟩ := ih
    obtain ⟨d,high,odd,rough,bad,_,_⟩ := minimal_binary_divisors (max B P)
    have dp : 0<d := by omega
    have co : P.Coprime d := by
      by_contra nc
      obtain ⟨q,qp,qP,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
      exact rough q qp.two_le ((Nat.le_of_dvd pos qP).trans (le_max_right ..)) qd
    let off := 4*M*k
    obtain ⟨z,zx,zd⟩ := Nat.chineseRemainder co x (d-off%d)
    have lift : 4*M∣P*d := base.trans (dvd_mul_right P d)
    refine ⟨P*d,z,Nat.mul_pos pos dp,lift,(zx.of_dvd base).trans xa,?_⟩
    intro y yz
    have old := previous y ((yz.of_dvd (dvd_mul_right P d)).trans zx)
    refine ⟨old.1,?_⟩
    intro i il
    by_cases earlier : i<k
    · exact old.2 i earlier
    have same : i=k := by omega
    subst i
    have target : (d-off%d)+off ≡ 0 [MOD d] := by
      have le := (Nat.mod_lt off dp).le
      apply Nat.modEq_zero_iff_dvd.mpr
      have eq : d-off%d+off=d*(1+off/d) := calc
        _ = (d-off%d)+(off%d+d*(off/d)) := by rw [Nat.mod_add_div]
        _ = d*(1+off/d) := by rw [←Nat.add_assoc,Nat.sub_add_cancel le,Nat.mul_add,Nat.mul_one]
      exact ⟨_,eq⟩
    have yd := ((yz.of_dvd (dvd_mul_left d P)).trans zd).add (Nat.ModEq.refl off)
    exact ⟨d,by omega,Nat.modEq_zero_iff_dvd.mp (yd.trans target),odd,
      fun s lo hi sd => rough s lo (hi.trans (le_max_left ..)) sd,bad⟩

theorem arbitrarily_long_binary_gaps (M a L : ℕ) (mp : 0<M) (ar : a%4=2) :
    ∃ P x : ℕ, 0<P ∧ 4*M∣P ∧ x≡a [MOD 4*M] ∧ ∀ j : ℕ, ∀ i<L,
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) →
        n.factorization 5%4=2 → 16≤padicValNat 2 n → 16≤n.factorization 5 →
        padicValNat 2 n≠x+P*j+4*M*i := by
  obtain ⟨P,x,pos,div,xa,run⟩ := excluded_binary_runs M a L mp ar L
  refine ⟨P,x,pos,div,xa,?_⟩
  intro j i il n h hs res big large eq
  have cong : x+P*j ≡ x [MOD P] := by
    simpa only [Nat.add_zero] using (Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right P j))
  obtain ⟨d,_,dm,odd,_,q,ql,qp,qr,qd⟩ := (run _ cong).2 i il
  exact binary_divisor_obstruction h hs res big large odd qp (by omega) (by omega) (by omega) qd (eq ▸ dm)

end FiveLeafProduct
