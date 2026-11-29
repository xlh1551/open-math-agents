import FourEightPrimePowerLayers
import FourEightBonusTable
namespace FourEightSupplier

private theorem power_of_period {a m s x y : ℕ} (per : a^m ≡ 1 [MOD s]) (eq : x ≡ y [MOD m]) :
    a^x ≡ a^y [MOD s] := by
  have reduce (z : ℕ) : a^z ≡ a^(z%m) [MOD s] := by
    calc
      a^z = a^(m*(z/m)+z%m) := by rw [Nat.add_comm,Nat.mod_add_div]
      _ = (a^m)^(z/m)*a^(z%m) := by rw [pow_add,pow_mul]
      _ ≡ 1^(z/m)*a^(z%m) [MOD s] := (per.pow _).mul_right _
      _ = a^(z%m) := by simp
  change x%m=y%m at eq
  exact ((reduce x).trans (eq ▸ Nat.ModEq.refl _)).trans (reduce y).symm

theorem periodic_pair {n r k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (rp : r.Prime) (dv : r^(k+1)∣n.factorization 5/4)
    {u : BonusRow} (ok : validBonus u=true) (atRow : r%u.period=u.residue)
    (exp : r^k ≡ 1 [MOD u.period]) :
    ∃ p q : ℕ, p≠q ∧ dividesWithOrder n (r^(k+1)) p ∧ dividesWithOrder n (r^(k+1)) q := by
  obtain ⟨sp,sr,sl,_,pl,rl,period,_⟩ := of_decide_eq_true ok
  rw [FermatIndexClosure.power_eq pl] at period
  have per : 625^u.period ≡ 1 [MOD u.supplier] := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1<u.supplier by omega)] using period
  have ex : r^(k+1) ≡ r [MOD u.period] := by simpa only [pow_succ,one_mul] using exp.mul_right r
  have low := power_of_period per exp
  have high := power_of_period per ex
  have congr := (high.add low).add_right 2
  rw [pow_one, Nat.add_assoc (625^r) 625 2] at congr
  have forbidden := Nat.modEq_zero_iff_dvd.mpr (bonus_divisor ok atRow)
  exact double_layer h hs four rp dv sp sl sr (Nat.modEq_zero_iff_dvd.mp (congr.trans forbidden))

theorem row_coprimality : bonusRows.all (fun u => decide (Nat.Coprime u.residue u.period))=true := by
  decide +kernel

theorem totient_pair {n r k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (rp : r.Prime) (dv : r^(k+1)∣n.factorization 5/4)
    {u : BonusRow} (mem : u∈bonusRows) (atRow : r%u.period=u.residue) (multiple : u.period.totient∣k) :
    ∃ p q : ℕ, p≠q ∧ dividesWithOrder n (r^(k+1)) p ∧ dividesWithOrder n (r^(k+1)) q := by
  have cop := of_decide_eq_true (List.all_eq_true.mp row_coprimality u mem)
  have cr : r.Coprime u.period := by
    change Nat.gcd r u.period=1
    rw [Nat.gcd_comm,Nat.gcd_rec u.period r,atRow]
    exact cop
  obtain ⟨j,hj⟩ := multiple
  apply periodic_pair h hs four rp dv (List.all_eq_true.mp rows_verified u mem) atRow
  rw [hj,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient cr).pow j

theorem first_layer {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4)
    (rp : r.Prime) (dv : r∣n.factorization 5/4) (hit : hitsBonus r=true) :
    ∃ p q : ℕ, p≠q ∧ dividesWithOrder n r p ∧ dividesWithOrder n r q := by
  obtain ⟨u,mem,ar⟩ := List.any_eq_true.mp hit
  simpa only [zero_add,pow_one] using totient_pair (k:=0) h hs four rp
    (by simpa only [zero_add,pow_one] using dv) mem (of_decide_eq_true ar) (dvd_zero _)
end FourEightSupplier
