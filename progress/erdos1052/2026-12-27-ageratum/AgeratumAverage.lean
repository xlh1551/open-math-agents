import AgeratumTotient

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C D M Q V t x : ℕ} {P : Finset ℕ}

-- For a given offset n each surviving translate occupies a distinct unit
-- position in [n,n+Q). Taking shifts in [0,V) is what makes this injective.
theorem agr_column (mp : 0<M) (base : Q=M*V) (n : ℕ) :
    ((range V).filter fun j => Q.Coprime (n+M*j)).card≤Q.totient := by
  rw [←Nat.filter_coprime_Ico_eq_totient Q n]
  apply card_le_card_of_injOn (fun j => n+M*j)
  · intro j hj
    obtain ⟨mem,co⟩ := mem_filter.mp hj
    have lt := Nat.mul_lt_mul_of_pos_left (mem_range.mp mem) mp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right n _,by change n+M*j<n+Q;omega⟩,co⟩
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left mp (Nat.add_left_cancel eq)

theorem agr_average (mp : 0<M) (vp : 0<V) (base : Q=M*V)
    (ratio : 8*C*Q.totient≤V) (P : Finset ℕ) :
    ∃ j<V, 8*C*(P.filter fun n => Q.Coprime (n+M*j)).card≤P.card := by
  have total :
      (∑ j∈range V, (P.filter fun n => Q.Coprime (n+M*j)).card)≤P.card*Q.totient := by
    calc
      _ = ∑ n∈P, ((range V).filter fun j => Q.Coprime (n+M*j)).card := by
        simp_rw [Finset.card_filter]
        exact sum_comm
      _ ≤ ∑ _n∈P, Q.totient := sum_le_sum fun n _ => agr_column mp base n
      _ = _ := by rw [sum_const,smul_eq_mul]
  by_contra miss
  have strict : (∑ _j∈range V, P.card) <
      ∑ j∈range V, 8*C*(P.filter fun n => Q.Coprime (n+M*j)).card := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr vp.ne')
    intro j hj
    exact lt_of_not_ge fun h => miss ⟨j,mem_range.mp hj,h⟩
  rw [sum_const,smul_eq_mul,card_range,←mul_sum] at strict
  apply strict.not_ge
  calc
    _ ≤ 8*C*(P.card*Q.totient) := Nat.mul_le_mul_left _ total
    _ = 8*C*Q.totient*P.card := by ring
    _ ≤ V*P.card := Nat.mul_le_mul_right _ ratio

theorem agr_shift (cut : D=2^(16*C*C.factorial)) (cd : C≤D) (P : Finset ℕ) :
    ∃ z, C.factorial∣z ∧
      8*C*(P.filter fun n => D.factorial.Coprime (n+z)).card≤P.card := by
  obtain ⟨V,base⟩ := Nat.factorial_dvd_factorial cd
  have mp := Nat.factorial_pos C
  have vp : 0<V := Nat.pos_of_mul_pos_left
    (show 0<C.factorial*V by rw [←base];exact Nat.factorial_pos _)
  have ratio : 8*C*D.factorial.totient≤V := by
    apply Nat.le_of_mul_le_mul_left _ mp
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      _ = 16*C*C.factorial*D.factorial.totient := by ring
      _ ≤ 2*D.factorial := agr_factorial_mass cut
      _ = 2*(C.factorial*V) := congrArg (2*·) base
  obtain ⟨j,_,le⟩ := agr_average mp vp base ratio P
  exact ⟨C.factorial*j,dvd_mul_right _ _,le⟩

theorem agr_thin (cp : 0<C) (cut : D=2^(16*C*C.factorial)) (cd : C≤D)
    (upper : t*P.card≤C*x) :
    ∃ z : ℕ, ∃ R : Finset ℕ, C.factorial∣z ∧ 8*t*R.card≤x ∧
      ∀ n∈P, n∉R → ∃p : ℕ, p.Prime ∧ p≤D ∧ p∣n+z := by
  obtain ⟨z,dv,le⟩ := agr_shift cut cd P
  let R := P.filter fun n => D.factorial.Coprime (n+z)
  refine ⟨z,R,dv,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ cp
    calc
      _ = t*(8*C*R.card) := by ring
      _ ≤ t*P.card := Nat.mul_le_mul_left _ le
      _ ≤ C*x := upper
  intro n hn nr
  have bad : ¬D.factorial.Coprime (n+z) := fun h => nr (mem_filter.mpr ⟨hn,h⟩)
  obtain ⟨p,pp,fac,hit⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact ⟨p,pp,pp.dvd_factorial.mp fac,hit⟩

#print axioms agr_column
#print axioms agr_average
#print axioms agr_shift
#print axioms agr_thin

end FiveSeedForest
