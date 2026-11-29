import FourEightDoubleSpecial
namespace FourEightSupplier
open EvenFiveSource
theorem two_for_progression {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (C : Closed (simple n)) (rp : r.Prime) (dv : r∣n.factorization 5/4) (res : r%39=10) :
    ∃ p q : ℕ, p≠q ∧ largeWitness n r p ∧ largeWitness n r q := by
  have odd := (Nat.odd_iff.mpr (by omega) : Odd (n.factorization 5/4)).of_dvd_nat dv
  have fa : 626∣625^r+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 625 1
  obtain ⟨v,eqn⟩ := fa
  have big := seed_large (d:=r) (by omega)
  have vb : 157<v := by omega
  have per : 625^39 ≡ 1 [MOD 79] := by decide +kernel
  have val : 625^r ≡ 625^10 [MOD 79] := by
    calc
      625^r = 625^(39*(r/39)+10) := by congr 1;omega
      _ = (625^39)^(r/39)*625^10 := by rw [pow_add,pow_mul]
      _ ≡ 1^(r/39)*625^10 [MOD 79] := (per.pow _).mul_right _
      _ = 625^10 := by simp
  have r79 := congrArg (fun k : ℕ => k%79) eqn
  change (625^r+1)%79=(626*v)%79 at r79
  rw [Nat.add_mod,Nat.mul_mod,val] at r79
  have mod79 : 79∣v+1 := by omega
  exact double_from_cofactor h hs four C rp dv eqn (dvd_refl _) (Or.inr (by omega)) (by omega)
    (block_parent C (by norm_num : Nat.Prime 79) (by decide) (by decide)
      (by decide : 157∈required++[313]) mod79 (by decide) vb)
end FourEightSupplier
