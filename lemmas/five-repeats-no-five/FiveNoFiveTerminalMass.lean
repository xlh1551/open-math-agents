import FiveNoFiveTail
namespace FiveNoFive
open Finset
open OrdinaryDyadicSupport (SmoothData)

def geomTotal (B : Finset ℕ) : ℚ := ∏b∈B,(b:ℚ)/(b-1)
def reciprocal (T : Finset ℕ) : ℚ := ∑u∈T,1/(u:ℚ)
def terminalRatio (t : ℕ) : ℚ := ((t:ℚ)+1)/(2*(t-1))

theorem terminal_mass_with_exclusions {P B : Finset ℕ} (H : SmoothData P B)
    (evenShift : ∀p∈P,2∣p+1) {t : ℕ} (tp : 2≤t)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉P) ∧ k.primeFactors⊆B) :
    ∑p∈terminals P B t,weight p ≤ terminalRatio t*(geomTotal B-reciprocal K) := by
  classical
  let A := terminals P B t
  let f (p : ℕ) := (p+1)/2
  let C := A.image f
  have props (p : ℕ) (pm : p∈A) : p∈P ∧ t<p ∧ 2*f p=p+1 ∧ (f p).primeFactors⊆B := by
    obtain ⟨pu,smoothP⟩ := mem_filter.mp pm
    obtain ⟨pp,pt⟩ := mem_filter.mp pu
    have eq : 2*f p=p+1 := Nat.mul_div_cancel' (evenShift p pp)
    have dv : f p∣p+1 := eq ▸ dvd_mul_left _ _
    exact ⟨pp,pt,eq,(Nat.primeFactors_mono dv (by omega)).trans smoothP⟩
  have inj : Set.InjOn f A := by
    intro p pm q qm eq
    have ep := (props p pm).2.2.1
    have eq' := (props q qm).2.2.1
    omega
  have dis : Disjoint C K := disjoint_left.mpr fun u uc uk => by
    obtain ⟨p,pm,rfl⟩ := mem_image.mp uc
    obtain ⟨pp,pt,ep,_⟩ := props p pm
    rcases (known _ uk).2.1 with kl|forbidden
    · omega
    · apply forbidden;rw [show 2*f p-1=p by omega];exact pp
  have cap := smooth_mass (C∪K) B H.bases (by
    intro u um
    rcases mem_union.mp um with left|right
    · obtain ⟨p,pm,rfl⟩ := mem_image.mp left
      obtain ⟨_,_,ep,supp⟩ := props p pm
      exact ⟨by omega,supp⟩
    · exact ⟨(known u right).1,(known u right).2.2⟩)
  rw [sum_union dis] at cap
  have rb : (0:ℚ)≤terminalRatio t := by
    have h : (2:ℚ)≤t := by exact_mod_cast tp
    unfold terminalRatio
    exact div_nonneg (by positivity) (by linarith)
  calc ∑p∈A,weight p ≤ ∑p∈A,terminalRatio t*(1/(f p:ℚ)) := by
         apply sum_le_sum
         intro p pm
         obtain ⟨_,pt,ep,_⟩ := props p pm
         have eq : 2*(f p:ℚ)=p+1 := by exact_mod_cast ep
         have t2 : (2:ℚ)≤t := by exact_mod_cast tp
         have gt : (t:ℚ)<p := by exact_mod_cast pt
         have h1 : (0:ℚ)<(f p:ℚ) := by linarith
         have h2 : (0:ℚ)<(p:ℚ)-1 := by linarith
         have h3 : (0:ℚ)<2*((t:ℚ)-1) := by linarith
         unfold terminalRatio weight
         rw [div_mul_div_comm,div_le_div_iff₀ h2 (mul_pos h3 h1)]
         nlinarith only [eq,gt,congrArg (fun x : ℚ => (t:ℚ)*x) eq]
       _ = terminalRatio t*reciprocal C := by rw [←mul_sum];congr 1;exact (sum_image (f:=fun u : ℕ => 1/(u:ℚ)) inj).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold reciprocal geomTotal;linarith only [cap]) rb

theorem terminal_mass {P B : Finset ℕ} (H : SmoothData P B)
    (evenShift : ∀p∈P,2∣p+1) {t : ℕ} (tp : 2≤t)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ 2*k≤t+1 ∧ k.primeFactors⊆B) :
    ∑p∈terminals P B t,weight p ≤ terminalRatio t*(geomTotal B-reciprocal K) :=
  terminal_mass_with_exclusions H evenShift tp K (fun k km =>
    ⟨(known k km).1,Or.inl (known k km).2.1,(known k km).2.2⟩)

theorem sharp_high_reciprocal {P B : Finset ℕ} (H : SmoothData P B)
    (evenShift : ∀p∈P,2∣p+1) {t : ℕ} (tp : 2≤t) (K : Finset ℕ) {count : ℕ}
    (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉P) ∧ k.primeFactors⊆B)
    (ct : (smallTerminals P B t).card≤count) :
    reciprocal (large P t) ≤
      2*((count:ℚ)/t+terminalRatio t*(geomTotal B-reciprocal K)) := by
  have le : reciprocal (large P t)≤∑p∈large P t,weight p := by
    apply sum_le_sum
    intro p pm
    have b : (2:ℚ)<p := by exact_mod_cast H.big p (mem_filter.mp pm).1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have tail := forest_tail_sharp H t tp
  have mass := terminal_mass_with_exclusions H evenShift tp K known
  have card : ((smallTerminals P B t).card:ℚ)≤count := by exact_mod_cast ct
  have d := div_le_div_of_nonneg_right card (by positivity : (0:ℚ)≤t)
  linarith only [le,tail,mass,d]

theorem high_reciprocal {P B : Finset ℕ} (H : SmoothData P B)
    (evenShift : ∀p∈P,2∣p+1) {t : ℕ} (tp : 2≤t) (K V : Finset ℕ)
    (known : ∀k∈K,k≠0 ∧ 2*k≤t+1 ∧ k.primeFactors⊆B) (low : small P t⊆V) :
    reciprocal (large P t) ≤
      2*((V.card:ℚ)/t+terminalRatio t*(geomTotal B-reciprocal K)) := by
  apply le_trans (b:=∑p∈large P t,weight p)
  · apply sum_le_sum
    intro p pm
    have b : (2:ℚ)<p := by exact_mod_cast H.big p (mem_filter.mp pm).1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have tail := forest_tail H t tp
    have mass := terminal_mass H evenShift tp K known
    have card : ((small P t).card:ℚ)≤V.card := by exact_mod_cast card_le_card low
    have d := div_le_div_of_nonneg_right card (by positivity : (0:ℚ)≤t)
    linarith only [tail,mass,d]
end FiveNoFive
