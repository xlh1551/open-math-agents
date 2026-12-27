import CyclamenChecks

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def cypLow : Finset ℕ :=
  {37,43,67,157,211,151,271,373,577,607,631,1291,1801,1087,2311,3001,4027,2887}

def cypOne : Finset ℕ := {37,67,157,271,373,607,631,1087}
def cypTwo : Finset ℕ := {37,67,157,151,271,607,631}

variable {n q s : ℕ} {S E V : Finset ℕ} {v : ChvVector}

/-- A low key different from 373 must be the actual prime. -/
theorem cyp_actual (m : q ∈ cypKeys n S true) (ne : q ≠ 373) : q ∈ cedPaid n S := by
  obtain ⟨p, pm, rfl⟩ := mem_image.mp m
  rw [crc_same (fun h => ne h.2)]
  exact pm

theorem cyp_away (eq : cypKeys n S true ∩ cypLow = E)
    (qm : q ∈ cypKeys n S true \ E) : q ∉ cypLow := by
  obtain ⟨mem, out⟩ := mem_sdiff.mp qm
  rw [←eq] at out
  exact fun hit => out (mem_inter.mpr ⟨mem, hit⟩)

/-- At either residual vector use the binary estimate alone. The selected
keys have the specified product, while r bounds all other paid keys. -/
theorem cyp_residual (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : true = true ↔ n.factorization 11 = 2) (hb : true = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (hv : chvVector (sourceForest n S 2) 53 = v)
    (he : cypKeys n S true ∩ cypLow = E)
    (p : ℕ → ℚ) (r : ℚ) (pos : ∀ q ∈ cedPaid n S, 0 ≤ p (cwlKey true q))
    (pay : ∀ q ∈ cedPaid n S, p (cwlKey true q) ≤ ctiY false q)
    (rest : r ≤ ∏ q ∈ cypKeys n S true \ E, p q) :
    let M := chvProduct 53 v
    ctoFloor true * ((∏ q ∈ E, p q) * r) ≤ csmRatio (Nat.log2 M+1) M * (1+1/2^30) := by
  intro M
  let T := sourceForest n S 2
  have size : oddCost (crlLabels 53) T = 10 := by rw [←shape]; exact cost
  have prod : M = aubOdd S T := by
    unfold M
    have e := (cfv_expand (t := 53) (Or.inr rfl) T size).2.1
    rw [←shape] at e
    rw [←hv]
    exact e
  have index : padicValNat 2 n+1-charge T 2 = Nat.log2 (aubOdd S T)+1 := chv_index D
  obtain ⟨L, roots⟩ := cyp_select D large cost hb
  have free := cyp_binary_free D hb (cyp_closed D hb roots)
  have upper := cyp_binary_y (b := true) D cost zero_le_one (by rw [mul_one]; exact free)
  dsimp only at upper
  rw [mul_one] at upper
  rw [prod, ←index]
  apply le_trans _ upper
  apply mul_le_mul_of_nonneg_left _ (cto_floor_pos true).le
  have sub : E ⊆ cypKeys n S true := by rw [←he]; exact inter_subset_left
  have nn : 0 ≤ ∏ q ∈ E, p q := by
    apply prod_nonneg
    intro q h
    obtain ⟨k, m, rfl⟩ := mem_image.mp (sub h)
    exact pos k m
  apply le_trans (mul_le_mul_of_nonneg_left rest nn)
  rw [mul_comm, prod_sdiff sub, cypKeys, prod_image (cyp_inj D large ha)]
  exact prod_le_prod pos pay

def cypSharp (q : ℕ) : ℚ := if q = 373 then 999/1000 else ctiY false q

/-- The actual prime 373 would require a fourth 17-shift. -/
theorem cyp_no373 (D : Data n S) (shape : S = crlLabels 53)
    (hv : chvVector (sourceForest n S 2) 53 = (1,3,2,1,3))
    (he : cypKeys n S true ∩ cypLow = cypOne) : 373 ∉ cedPaid n S := by
  intro bad
  have sub : cypOne ⊆ cypKeys n S true := by rw [←he]; exact inter_subset_left
  have four : ({67,271,373,1087} : Finset ℕ) ⊆ ctrGroup n S 17 := by
    intro q h
    have cert : ∀ p ∈ ({67,271,373,1087} : Finset ℕ), p ∈ cypOne ∧ 17 ∣ p+1 := by decide
    refine mem_filter.mpr ⟨?_, (cert q h).2⟩
    by_cases eq : q = 373
    · rwa [eq]
    exact cyp_actual (sub (cert q h).1) eq
  have few := (card_le_card four).trans (ctr_count D (by rw [shape]; decide))
  have three : charge (sourceForest n S 2) 17 = 3 := congrArg (fun x : ChvVector => x.2.1) hv
  rw [three] at few
  exact (by decide : ¬({67,271,373,1087} : Finset ℕ).card ≤ 3) few

theorem cyp_sharp (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (out : 373 ∉ cedPaid n S) (m : q ∈ cedPaid n S) :
    cypSharp (cwlKey true q) ≤ ctiY false q := by
  unfold cypSharp
  split_ifs with hit
  · obtain ⟨ne, once⟩ := cwl_hits hit
    have miss := clv_eleven D large (ha.mp rfl) (ced_anchor n S (ctr_member m)) ne
    rcases cto_hit D (cis_left D m) with small|big
    · rw [shape] at small
      have cert : ∀ p ∈ ctoFiftyThree, p ≠ 43 → p ≠ 373 → 11 ∣ p+1 → ¬11^2 ∣ p+1 →
          (999:ℚ)/1000 ≤ ctiY false p := by decide +kernel
      exact cert q (List.mem_toFinset.mp small) ne (fun e => out (e ▸ m)) once miss
    exact le_trans (by norm_num) (cwl_far big)
  exact cwl_left D large ha m

theorem cyp_low_one (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : true = true ↔ n.factorization 11 = 2) (hb : true = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (hv : chvVector (sourceForest n S 2) 53 = (1,3,2,1,3))
    (he : cypKeys n S true ∩ cypLow = cypOne) : False := by
  let v : ChvVector := (1,3,2,1,3)
  let h := crwH 53 v
  let g := fun s => h s - cypDebit true cypOne s
  let r := cypWeight (crlLabels 53) true 2 cypLow g
  have correct : ∀ s ∈ S, h s = charge (sourceForest n S 2) s := by
    have e := crw_equal (t := 53) (Or.inr rfl) (sourceForest n S 2)
    rw [hv, ←shape] at e
    exact e
  have rest : r ≤ ∏ q ∈ cypKeys n S true \ cypOne, cypSharp q := by
    unfold r
    rw [←shape]
    apply le_trans (cyp_rest D large ha (by decide : 2 ≤ 2)
      (by decide : cwlFlags ⊆ cypLow) he.symm h correct)
    apply le_of_eq
    apply prod_congr rfl
    intro q qm
    have ne : q ≠ 373 := fun e => cyp_away he qm (by rw [e]; decide)
    rw [cypSharp, if_neg ne]
    rfl
  have nn (q : ℕ) (m : q ∈ cedPaid n S) : 0 ≤ cypSharp (cwlKey true q) := by
    unfold cypSharp
    split
    · norm_num
    exact (cwl_pos true (cis_left D m).1.one_lt).le
  have upper := cyp_residual D large cost ha hb shape hv he cypSharp r nn
    (fun _ m => cyp_sharp D large ha shape (cyp_no373 D shape hv he) m) rest
  have cert : let M := chvProduct 53 v;
      csmRatio (Nat.log2 M+1) M * (1+1/2^30) <
        ctoFloor true * ((∏ q ∈ cypOne, cypSharp q) * r) := by
    unfold r g h v
    decide +kernel
  exact cert.not_ge upper

theorem cyp_smooth (ps : List ℕ) (f : ℕ → ℕ) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, p.Prime) (hi : (∏ p ∈ ps.toFinset, p^f p) ≤ 262144) :
    (∏ p ∈ ps.toFinset, p^f p) ∈ cspSmooth 262144 1 ps := by
  induction ps with
  | nil => simp [cspSmooth]
  | cons p ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ ps.toFinset := by simpa using fresh
    rw [List.toFinset_cons, prod_insert miss] at hi ⊢
    have pp := pr p (by simp)
    have facts (s : ℕ) (h : s ∈ ps) := pr s (List.mem_cons_of_mem _ h)
    have pos : 0 < ∏ s ∈ ps.toFinset, s^f s :=
      prod_pos fun s sm => pow_pos (facts s (List.mem_toFinset.mp sm)).pos _
    have lb := Nat.le_mul_of_pos_left (∏ s ∈ ps.toFinset, s^f s) (pow_pos pp.pos (f p))
    rw [cspSmooth]
    exact List.mem_flatMap.mpr ⟨_, ih rest facts (lb.trans hi),
      csp_powers pp hi (csp_limit pp pos hi (by decide))⟩

/-- Small residual shifts supported only at two and 79. The sieve tests
only necessary conditions on y = q+1. -/
theorem cyp_pure (el : cisEligible S q) (miss : q ∉ cypLow)
    (pure : (q+1).primeFactors ⊆ {2,79}) (dv : 79 ∣ q+1) (hi : q+1 ≤ 262144) :
    q = 10111 ∨ q = 49927 := by
  let ps : List ℕ := [2,79]
  have eq : q+1 = ∏ p ∈ ps.toFinset, p^((q+1).factorization p) := by
    rw [show ps.toFinset = {2,79} by decide]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans ?_
    apply prod_subset pure
    intro p _ out
    have z : (q+1).factorization p = 0 := by
      by_contra ne
      exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using ne)
    rw [z, pow_zero]
  have hit : q+1 ∈ cspSmooth 262144 1 ps := by
    exact eq.symm ▸ cyp_smooth ps (q+1).factorization (by decide) (by decide) (eq ▸ hi)
  have cert : ∀ y ∈ cspSmooth 262144 1 [2,79], (y-1)%6 = 1 → 79 ∣ y →
      y-1 ∉ cypLow → cspSieve (y-1) = true → y-1 = 10111 ∨ y-1 = 49927 := by
    decide +kernel
  exact cert _ hit el.2.1 dv miss (csp_sieve el.1)

def cyp53 : ℚ := 999550/1000000
def cypMid : ℚ := 999898/1000000
def cypFar : ℚ := 999992/1000000

theorem cyp_53 (D : Data n S) (shape : S = crlLabels 53)
    (el : cisEligible S q) (miss : q ∉ cypLow) (dv : 53 ∣ q+1) :
    cyp53 ≤ ctiY false q := by
  rcases cto_hit D el with small|big
  · rw [shape] at small
    have cert : ∀ p ∈ ctoFiftyThree, p ∉ cypLow → 53 ∣ p+1 → cyp53 ≤ ctiY false p := by
      decide +kernel
    exact cert q (List.mem_toFinset.mp small) miss dv
  exact le_trans (by norm_num [cyp53]) (cwl_far big)

theorem cyp_large_y (gt : 262144 < q+1) : cypFar ≤ ctiY false q := by
  have le : (262144:ℚ) ≤ q+1 := by exact_mod_cast gt.le
  apply le_trans _ (cti_loss false q)
  unfold cypFar
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<262144) le]

theorem cyp_short_y (hit : q = 10111 ∨ q = 49927) : cypMid ≤ ctiY false q := by
  rcases hit with rfl|rfl
  · decide +kernel
  exact le_trans (by norm_num [cypMid]) (cwl_far (by decide))

theorem cyp_debit_mono (sub : E ⊆ V) (s : ℕ) : cypDebit true E s ≤ cypDebit true V s :=
  sum_le_sum_of_subset sub

theorem cyp_tokens (ne : q ≠ 373) (hit : s ∣ q+1) : 1 ≤ cruMult true q s := by
  rw [cruMult, if_neg (fun h => ne h.2)]
  split_ifs <;> decide

theorem cyp_many (hit : ∀ q ∈ V, q ≠ 373 ∧ s ∣ q+1) :
    V.card ≤ cypDebit true V s := by
  simpa only [sum_const, smul_eq_mul, mul_one, cypDebit] using
    (sum_le_sum (s := V) (f := fun _ => (1:ℕ)) (g := fun q => cruMult true q s)
      (fun q m => cyp_tokens (hit q m).1 (hit q m).2))

theorem cyp_uniform {x : ℚ} {k : ℕ} (nn : 0 ≤ x) (le : x ≤ 1)
    (count : V.card ≤ k) (pay : ∀ q ∈ V, x ≤ ctiY false q) :
    x^k ≤ ∏ q ∈ V, ctiY false q := by
  apply le_trans (pow_le_pow_of_le_one nn le count)
  rw [←prod_const]
  exact prod_le_prod (fun _ _ => nn) pay

/-- Only one of the two small pure-79 keys can remain, because together
their capped 79-debit is three. Other keys have shift above 2^18. -/
theorem cyp_pure_product (count : cypDebit true V 79 ≤ 2)
    (hit : ∀ q ∈ V, q ≠ 373 ∧ 79 ∣ q+1)
    (short : ∀ q ∈ V, q+1 ≤ 262144 → q = 10111 ∨ q = 49927) :
    cypMid * cypFar ≤ ∏ q ∈ V, ctiY false q := by
  have card := (cyp_many hit).trans count
  have nn : 0 ≤ cypFar := by norm_num [cypFar]
  have le : cypFar ≤ 1 := by norm_num [cypFar]
  have unique (q : ℕ) (qm : q ∈ V) (p : ℕ) (pm : p ∈ V) (ne : p ≠ q)
      (qs : q+1 ≤ 262144) (ps : p+1 ≤ 262144) : False := by
    have sub : ({p,q} : Finset ℕ) ⊆ V := insert_subset pm (singleton_subset_iff.mpr qm)
    have cap := (cyp_debit_mono sub 79).trans count
    rcases short q qm qs with rfl|rfl <;> rcases short p pm ps with rfl|rfl
    · exact ne rfl
    · exact (by decide : ¬cypDebit true {49927,10111} 79 ≤ 2) cap
    · exact (by decide : ¬cypDebit true {10111,49927} 79 ≤ 2) cap
    exact ne rfl
  by_cases small : ∃ q ∈ V, q+1 ≤ 262144
  · obtain ⟨q, qm, qs⟩ := small
    have few : (V.erase q).card ≤ 1 := by
      have e := card_erase_add_one qm
      omega
    have rest : cypFar^1 ≤ ∏ p ∈ V.erase q, ctiY false p := by
      apply cyp_uniform nn le few
      intro p m
      obtain ⟨ne, pm⟩ := mem_erase.mp m
      exact cyp_large_y (lt_of_not_ge (unique q qm p pm ne qs))
    rw [pow_one] at rest
    rw [←mul_prod_erase V (ctiY false) qm]
    have step := cyp_short_y (short q qm qs)
    exact mul_le_mul step rest nn ((by norm_num [cypMid] : 0 ≤ cypMid).trans step)
  apply le_trans (by norm_num [cypMid, cypFar] : cypMid * cypFar ≤ cypFar^2)
  exact cyp_uniform nn le card fun q m => cyp_large_y (lt_of_not_ge fun h => small ⟨q,m,h⟩)

theorem cyp_available (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (hv : chvVector (sourceForest n S 2) 53 = (0,2,3,1,4))
    (he : cypKeys n S true ∩ cypLow = cypTwo) (sm : s ∈ S) :
    cypDebit true (cypKeys n S true \ cypTwo) s ≤
      (if s = 53 then 1 else if s = 79 then 2 else 0) := by
  have sub : cypTwo ⊆ cypKeys n S true := by rw [←he]; exact inter_subset_left
  have cap := cyp_count D large ha sm sub
  have eq := crw_equal (t := 53) (Or.inr rfl) (sourceForest n S 2)
  rw [hv, ←shape] at eq
  rw [←eq s sm] at cap
  have cert : ∀ p ∈ crlLabels 53, crwH 53 (0,2,3,1,4) p ≤
      (if p = 53 then 1 else if p = 79 then 2 else 0) + cypDebit true cypTwo p := by
    decide +kernel
  exact Nat.le_of_add_le_add_right (cap.trans (cert s (shape ▸ sm)))

theorem cyp_support (D : Data n S)
    (he : cypKeys n S true ∩ cypLow = cypTwo)
    (cap : ∀ p ∈ S, cypDebit true (cypKeys n S true \ cypTwo) p ≤
      (if p = 53 then 1 else if p = 79 then 2 else 0))
    (qm : q ∈ cypKeys n S true \ cypTwo) (no : ¬53 ∣ q+1) :
    q ≠ 373 ∧ 79 ∣ q+1 ∧ (q+1).primeFactors ⊆ {2,79} := by
  have ne : q ≠ 373 := fun e => cyp_away he qm (by rw [e]; decide)
  have el := cis_left D (cyp_actual (mem_sdiff.mp qm).1 ne)
  have only (s : ℕ) (sm : s ∈ S) (dv : s ∣ q+1) : s = 79 := by
    have le := (cyp_debit_mono (singleton_subset_iff.mpr qm) s).trans (cap s sm)
    rw [cypDebit, sum_singleton] at le
    have used := (cyp_tokens ne dv).trans le
    by_cases eq : s = 53
    · exact (no (eq ▸ dv)).elim
    rw [if_neg eq] at used
    by_contra miss
    rw [if_neg miss] at used
    omega
  obtain ⟨s, sm, dv⟩ := el.2.2.2
  refine ⟨ne, (only s sm dv) ▸ dv, ?_⟩
  intro p pm
  rcases mem_insert.mp (el.2.2.1 pm) with eq|hit
  · exact mem_insert.mpr (Or.inl eq)
  exact mem_insert_of_mem (mem_singleton.mpr (only p hit (Nat.dvd_of_mem_primeFactors pm)))

theorem cyp_rest_two (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : true = true ↔ n.factorization 11 = 2) (shape : S = crlLabels 53)
    (hv : chvVector (sourceForest n S 2) 53 = (0,2,3,1,4))
    (he : cypKeys n S true ∩ cypLow = cypTwo) :
    cyp53 * (cypMid * cypFar) ≤ ∏ q ∈ cypKeys n S true \ cypTwo, ctiY false q := by
  let W := cypKeys n S true \ cypTwo
  let U := W.filter (fun q => 53 ∣ q+1)
  let R := W.filter (fun q => ¬53 ∣ q+1)
  have cap (s : ℕ) (sm : s ∈ S) := cyp_available D large ha shape hv he sm
  have left : cyp53 ≤ ∏ q ∈ U, ctiY false q := by
    have count : cypDebit true U 53 ≤ 1 :=
      (cyp_debit_mono (show U ⊆ W from filter_subset _ _) 53).trans
        (cap 53 (by rw [shape]; decide))
    have hit (q : ℕ) (qm : q ∈ U) : q ≠ 373 ∧ 53 ∣ q+1 := by
      obtain ⟨m, dv⟩ := mem_filter.mp qm
      exact ⟨fun e => cyp_away he m (by rw [e]; decide), dv⟩
    rw [←pow_one cyp53]
    apply cyp_uniform (by norm_num [cyp53]) (by norm_num [cyp53]) ((cyp_many hit).trans count)
    intro q qm
    obtain ⟨m, dv⟩ := mem_filter.mp qm
    exact cyp_53 D shape (cis_left D (cyp_actual (mem_sdiff.mp m).1 (hit q qm).1))
      (cyp_away he m) dv
  have right : cypMid * cypFar ≤ ∏ q ∈ R, ctiY false q := by
    have count : cypDebit true R 79 ≤ 2 :=
      (cyp_debit_mono (show R ⊆ W from filter_subset _ _) 79).trans
        (cap 79 (by rw [shape]; decide))
    have hit (q : ℕ) (qm : q ∈ R) :=
      cyp_support D he cap (mem_filter.mp qm).1 (mem_filter.mp qm).2
    apply cyp_pure_product count (fun q qm => ⟨(hit q qm).1, (hit q qm).2.1⟩)
    intro q qm hi
    have m := (mem_filter.mp qm).1
    obtain ⟨ne, dv, pure⟩ := hit q qm
    exact cyp_pure (cis_left D (cyp_actual (mem_sdiff.mp m).1 ne)) (cyp_away he m) pure dv hi
  apply le_trans (mul_le_mul left right (by norm_num [cypMid, cypFar])
    ((by norm_num [cyp53] : 0 ≤ cyp53).trans left))
  unfold U R
  rw [prod_filter_mul_prod_filter_not]

theorem cyp_low_two (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 10)
    (ha : true = true ↔ n.factorization 11 = 2) (hb : true = true ↔ ¬4 ∣ n.factorization 11)
    (shape : S = crlLabels 53) (hv : chvVector (sourceForest n S 2) 53 = (0,2,3,1,4))
    (he : cypKeys n S true ∩ cypLow = cypTwo) : False := by
  have upper := cyp_residual D large cost ha hb shape hv he (ctiY false) (cyp53 * (cypMid * cypFar))
    (fun _ m => (cwl_pos true (cis_left D m).1.one_lt).le)
    (fun _ m => cwl_left D large ha m) (cyp_rest_two D large ha shape hv he)
  have cert : let M := chvProduct 53 (0,2,3,1,4);
      csmRatio (Nat.log2 M+1) M * (1+1/2^30) <
        ctoFloor true * ((∏ q ∈ cypTwo, ctiY false q) * (cyp53 * (cypMid * cypFar))) := by
    decide +kernel
  exact cert.not_ge upper

#print axioms cyp_actual
#print axioms cyp_away
#print axioms cyp_residual
#print axioms cyp_no373
#print axioms cyp_sharp
#print axioms cyp_low_one
#print axioms cyp_smooth
#print axioms cyp_pure
#print axioms cyp_53
#print axioms cyp_large_y
#print axioms cyp_short_y
#print axioms cyp_debit_mono
#print axioms cyp_tokens
#print axioms cyp_many
#print axioms cyp_uniform
#print axioms cyp_pure_product
#print axioms cyp_available
#print axioms cyp_support
#print axioms cyp_rest_two
#print axioms cyp_low_two

end FiveSeedForest
