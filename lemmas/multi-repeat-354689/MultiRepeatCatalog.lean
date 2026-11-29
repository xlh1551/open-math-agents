import MultiRepeatPairs
namespace MultiRepeat
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def certificates : List (ℕ × ℕ) := [
  (4, 23873),
  (6, 257),
  (6, 1409),
  (9, 87041),
  (15, 65537),
  (15, 174653441),
  (16, 58851329),
  (23, 167772161),
  (24, 35601252353),
  (25, 469762049),
  (28, 1067299373057),
  (29, 2001454759937),
  (31, 2684354560001),
  (37, 2748779069441),
  (44, 1337006139375617),
  (48, 31525197391593473),
  (49, 7881299347898369),
  (49, 112589990684262401),
  (54, 180143985094819841),
  (83, 193428131138340667952988161),
  (92, 643728820428397742947544596481),
  (121, 467888254516290387262140085218681290753),
  (143, 3635021467360491572070322078441682925474807809)]

private def passes (z : ℕ × ℕ) : Bool :=
  let (s,p) := z
  decide (4≤s ∧ 2<p ∧ p%2=1 ∧ p%3=2 ∧ (p=23873 ∨ p<(2^(s+1)+1)^2) ∧
    (residue 354689 p s+1)%p=0 ∧ (residue 354689 (p^2) s+1)%(p^2)≠0)

theorem checked : certificates.all passes=true := by decide +kernel

theorem certify {s p : ℕ} (c : (s,p)∈certificates) :
    4≤s ∧ p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣354689^(2^s)+1 ∧ ¬p^2∣354689^(2^s)+1 := by
  have row := List.all_eq_true.mp checked (s,p) c
  simp only [passes,decide_eq_true_eq] at row
  obtain ⟨hs,hi,od,three,sz,div,once⟩ := row
  have dvd := test.mpr div
  have prime : p.Prime := by
    rcases sz with rfl|bound
    · norm_num
    · exact prime_of_test (Nat.odd_iff.mpr od) (by omega) bound dvd
  exact ⟨hs,prime,by omega,three,dvd,fun h => once (test.mp h)⟩

/-- In every recorded dyadic class there are two distinct repeated primes of
this same exact order, alongside the two primes already known to repeat. -/
theorem four_repeats {n p s u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (h17 : 17∈S) (h354689 : 354689^2∣n) (hu : Odd u) (ex : n.factorization 354689=2^s*u)
    (c : (s,p)∈certificates) :
    4≤(S.filter (fun q => q%3=2)).card ∧
    ∃ q∈S, q≠p ∧ q%3=2 ∧ p∈S ∧ q∣354689^(2^s)+1 ∧
        orderOf (354689:ZMod p)=2^(s+1) ∧ orderOf (354689:ZMod q)=2^(s+1) := by
  classical
  obtain ⟨hs,pp,p2,p3,div,once⟩ := certify c
  have bp : Nat.Prime 354689 := by norm_num
  have bm : 354689∈S := (hS _).2 ⟨bp,by decide,h354689⟩
  have bn : 354689∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨bp,(dvd_pow_self _ (by decide : 2≠0)).trans h354689,h.2.ne'⟩
  obtain ⟨q,qm,ne,q3,pm,qd,po,qo⟩ := seed_pair h hS ev bn (by omega) hu ex pp p2 p3 div once
  refine ⟨?_,q,qm,ne,q3,pm,qd,po,qo⟩
  have not17 (r : ℕ) (pr : r.Prime) (o : orderOf (354689:ZMod r)=2^(s+1)) : r≠17 := by
    rintro rfl
    have d := pred_multiple pr (Nat.two_pow_pos _) o
    have := Nat.le_of_dvd (by decide : 0<17-1) d
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤s+1)
    omega
  have notbase (r : ℕ) (dv : r∣354689^(2^s)+1) : r≠354689 := by
    rintro rfl
    have v := dvd_pow_self 354689 (Nat.two_pow_pos s).ne'
    exact bp.not_dvd_one ((Nat.dvd_add_iff_right v).mpr dv)
  have np := not17 p pp po
  have nq := not17 q ((hS _).1 qm).1 qo
  have pb := notbase p div
  have qb := notbase q qd
  let T : Finset ℕ := {p,q,17,354689}
  have card : T.card=4 := by simp [T,ne,Ne.symm ne,np,nq,pb,qb]
  rw [←card]
  apply Finset.card_le_card
  intro r rm
  simp only [T,Finset.mem_insert,Finset.mem_singleton] at rm
  rcases rm with rfl|rfl|rfl|rfl
  · exact Finset.mem_filter.mpr ⟨pm,p3⟩
  · exact Finset.mem_filter.mpr ⟨qm,q3⟩
  · exact Finset.mem_filter.mpr ⟨h17,by decide⟩
  · exact Finset.mem_filter.mpr ⟨bm,by decide⟩

#print axioms four_repeats
end MultiRepeat
