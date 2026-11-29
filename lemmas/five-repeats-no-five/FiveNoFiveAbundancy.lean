import FiveNoFiveLowTable
import FiveNoFiveResult
namespace FiveNoFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OrdinaryDyadicSupport (SmoothData smooth_actual)

def abundance (P : Finset ℕ) : ℚ := ∏p∈P,(1+1/(p:ℚ))
def repeatCeiling (S : Finset ℕ) (e : ℕ → ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ)^(e p))
def repeatedBound (S : Finset ℕ) : ℚ := repeatCeiling S (fun p => if p=11 then 2 else 4)

theorem actual_forest {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    SmoothData (ordinary n S) (insert 2 S) := by
  apply smooth_actual D.perfect
  · intro p pm
    obtain ⟨mem,p2,ns⟩ := mem_filter.mp pm
    exact ⟨mem,p2,simple D (Nat.prime_of_mem_primeFactors mem) p2 (Nat.dvd_of_mem_primeFactors mem) ns⟩
  · intro p pm
    rcases mem_insert.mp pm with rfl|rep
    · decide
    · exact ((D.repeated p).mp rep).1.two_le
  · exact mem_insert_self ..
  · intro p pm
    by_cases two : p=2
    · exact mem_union_right _ (mem_insert.mpr (Or.inl two))
    by_cases rep : p∈S
    · exact mem_union_right _ (mem_insert_of_mem rep)
    · exact mem_union_left _ (mem_filter.mpr ⟨pm,two,rep⟩)

theorem product_slack (T : Finset ℕ) :
    (1-reciprocal T)*abundance T ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [reciprocal,abundance]
  | @insert p T nf ih =>
    have sum0 : 0≤reciprocal T := by unfold reciprocal; positivity
    have prod0 : 0≤abundance T := by unfold abundance; positivity
    have p0 : (0:ℚ)≤1/(p:ℚ) := by positivity
    have step : (1-(1/(p:ℚ)+reciprocal T))*(1+1/(p:ℚ))≤1-reciprocal T := by
      nlinarith only [sq_nonneg (1/(p:ℚ)),mul_nonneg p0 sum0]
    simpa only [abundance,reciprocal,prod_insert nf,sum_insert nf,mul_assoc] using
      (mul_le_mul_of_nonneg_right step prod0).trans ih

theorem abundance_identity {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    (1+1/(2:ℚ)^padicValNat 2 n)*(∏p∈S,(1+1/(p:ℚ)^n.factorization p))*abundance (ordinary n S)=2 := by
  let W (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have all : ∏p∈n.primeFactors,W p=2 := by
    have fmt (p : ℕ) (pm : p∈n.primeFactors) : W p=((p:ℚ)^n.factorization p+1)/((p:ℚ)^n.factorization p) := by
      have h : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors pm).ne_zero
      unfold W;field_simp
    rw [prod_congr rfl fmt,prod_div_distrib]
    apply (div_eq_iff (prod_ne_zero_iff.mpr fun p pm => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors pm).ne_zero))).mpr
    have bal := (prod_eq_two_mul D.perfect).trans (congrArg (2*·) (prod_primeFactors_pow_self D.perfect.2.ne').symm)
    simp only [Nat.add_comm 1] at bal
    exact_mod_cast bal
  have sets : n.primeFactors=insert 2 (S∪ordinary n S) := by
    ext p
    constructor
    · intro pm
      by_cases two : p=2
      · exact mem_insert.mpr (Or.inl two)
      by_cases rep : p∈S
      · exact mem_insert_of_mem (mem_union_left _ rep)
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨pm,two,rep⟩))
    · intro pm
      rcases mem_insert.mp pm with rfl|rest
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
      rcases mem_union.mp rest with rep|ord
      · exact mem_of_repeated D rep
      · exact (mem_filter.mp ord).1
  have two : 2∉S∪ordinary n S := by
    intro pm
    rcases mem_union.mp pm with rep|ord
    · exact ((D.repeated 2).mp rep).2.1 rfl
    · exact (mem_filter.mp ord).2.1 rfl
  have dis : Disjoint S (ordinary n S) := disjoint_left.mpr fun p rep ord => (mem_filter.mp ord).2.2 rep
  have part : ∏p∈ordinary n S,W p=abundance (ordinary n S) := by
    apply prod_congr rfl
    intro p pm
    obtain ⟨mem,p2,ns⟩ := mem_filter.mp pm
    simp only [W,simple D (Nat.prime_of_mem_primeFactors mem) p2 (Nat.dvd_of_mem_primeFactors mem) ns,pow_one]
  rw [sets,prod_insert two,prod_union dis,part] at all
  simpa only [W,Nat.factorization_def n Nat.prime_two,Nat.cast_ofNat,mul_assoc] using all

theorem rep_exp_lower {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pm : p∈S) :
    (if p=11 then 2 else 4) ≤ n.factorization p := by
  obtain ⟨pp,_,sq⟩ := (D.repeated p).mp pm
  have lo := (pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mp sq
  split_ifs with eq
  · exact lo
  · have cases : p=17 ∨ p=19 ∨ p=41 ∨ p=53 ∨ p=79 := by
      rcases D.shape with one|one <;> rw [one] at pm <;> simp only [mem_insert,mem_singleton] at pm <;> tauto
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · have := exp17 D pm;omega
    · have := exp19 D pm;omega
    · have := exp41 D pm;omega
    · have := exp53 D pm;omega
    · have := exp79 D pm;omega

theorem bound_from_mass {n t : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (e : ℕ → ℕ) (floor : ∀p∈S,e p≤n.factorization p) {slackBound ceiling : ℚ} (tail : reciprocal (large (ordinary n S) t)≤slackBound)
    (productBound : abundance (small (ordinary n S) t)≤ceiling)
    (numeric : (1+1/(2:ℚ)^25)*repeatCeiling S e*ceiling<2*(1-slackBound)) : False := by
  let P := ordinary n S
  let T := large P t
  let A := small P t
  let F := (1+1/(2:ℚ)^padicValNat 2 n)*(∏p∈S,(1+1/(p:ℚ)^n.factorization p))
  have nonnegP (U : Finset ℕ) : 0≤abundance U := by unfold abundance;positivity
  have slack : (1-slackBound:ℚ)*abundance T ≤1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left tail 1) (nonnegP _)).trans (product_slack T)
  have part : abundance A*abundance T=abundance P := by
    simpa only [A,T,small,large,abundance,not_le] using (Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => p≤t) (fun p : ℕ => 1+1/(p:ℚ))) 
  have fBound : F≤(1+1/(2:ℚ)^25)*repeatCeiling S e := by
    unfold F repeatCeiling
    apply mul_le_mul
    · exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) big)) _
    · apply prod_le_prod (by intros;positivity)
      intro p pm
      have p2 : (2:ℚ)≤p := by exact_mod_cast ((D.repeated p).mp pm).1.two_le
      have p0 : (0:ℚ)<p := by linarith
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (floor p pm))) _
    · positivity
    · positivity
  have f0 : 0≤F := by dsimp [F];positivity
  have g0 : 0≤(1+1/(2:ℚ)^25)*repeatCeiling S e := by unfold repeatCeiling;positivity
  have smallBound := (mul_le_mul fBound productBound (nonnegP _) g0).trans_lt numeric
  have full : F*abundance A*abundance T=2 := by rw [mul_assoc,part];exact abundance_identity D
  have control := mul_le_mul_of_nonneg_left slack (mul_nonneg f0 (nonnegP A))
  linarith only [show (F*abundance A)*((1-slackBound)*abundance T)=(1-slackBound)*2 by rw [←full];ring,control,smallBound]

theorem bound_from_table {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    {t : ℕ} (tp : 2≤t) {slackBound : ℚ} (V K : Finset ℕ) (low : small (ordinary n S) t⊆V)
    (known : ∀k∈K,k≠0 ∧ 2*k≤t+1 ∧ k.primeFactors⊆insert 2 S)
    (cap : 2*((V.card:ℚ)/t+terminalRatio t*(geomTotal (insert 2 S)-reciprocal K))≤slackBound)
    (numeric : (1+1/(2:ℚ)^25)*repeatedBound S*abundance V<2*(1-slackBound)) : False := by
  let P := ordinary n S
  let T := large P t
  let A := small P t
  let F := (1+1/(2:ℚ)^padicValNat 2 n)*(∏p∈S,(1+1/(p:ℚ)^n.factorization p))
  have H := actual_forest D
  have evenShift (p : ℕ) (pm : p∈P) : 2∣p+1 := by
    obtain ⟨mem,p2,_⟩ := mem_filter.mp pm
    exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2).add_one
  have tail : reciprocal T≤slackBound := (high_reciprocal H evenShift tp K V known low).trans cap
  have aBound : abundance A≤abundance V := by
    apply prod_le_prod_of_subset_of_one_le low
    · intros;positivity
    · intros;exact le_add_of_nonneg_right (by positivity)
  exact bound_from_mass D big _ (fun _ pm => rep_exp_lower D pm) tail aBound numeric
end FiveNoFive
