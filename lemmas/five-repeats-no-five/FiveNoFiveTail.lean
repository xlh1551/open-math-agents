import FiveNoFiveSmoothMass
import OrdinarySmoothSupport
namespace FiveNoFive
open Finset
open OrdinaryDyadicSupport (SmoothData)

def large (P : Finset ℕ) (t : ℕ) := P.filter (fun p => t<p)
def small (P : Finset ℕ) (t : ℕ) := P.filter (fun p => p≤t)
def terminals (P B : Finset ℕ) (t : ℕ) := (large P t).filter (fun p => (p+1).primeFactors⊆B)
def weight (p : ℕ) : ℚ := 1/((p:ℚ)-1)

theorem forest_tail {P B : Finset ℕ} (H : SmoothData P B) (t : ℕ) (tp : 2≤t) :
    ∑p∈large P t,weight p ≤
      2*((small P t).card/(t:ℚ)+∑p∈terminals P B t,weight p) := by
  classical
  let U := large P t
  let A := terminals P B t
  let V := U \ A
  have subU : U⊆P := filter_subset _ _
  have subA : A⊆U := filter_subset _ _
  have pick (p : ℕ) (pm : p∈V) : ∃q∈P,q∣p+1 ∧ 2*q≤p+1 := by
    obtain ⟨pu,na⟩ := mem_sdiff.mp pm
    exact (H.next p (subU pu)).resolve_left fun sm => na (mem_filter.mpr ⟨pu,sm⟩)
  let f (p : ℕ) := if h:p∈V then (pick p h).choose else 0
  have spec (p : ℕ) (pm : p∈V) : f p∈P ∧ f p∣p+1 ∧ 2*f p≤p+1 := by
    rw [show f p=(pick p pm).choose from dif_pos pm]; exact (pick p pm).choose_spec
  have inj : Set.InjOn f V := by
    intro p pm q qm eq
    apply H.unique p (subU (mem_sdiff.mp pm).1) q (subU (mem_sdiff.mp qm).1)
      (f p) (spec p pm).1 (spec p pm).2.1
    rw [eq];exact (spec q qm).2.1
  let L := V.filter (fun p => f p≤t)
  let G := V.filter (fun p => ¬f p≤t)
  have subL : L⊆V := filter_subset _ _
  have subG : G⊆V := filter_subset _ _
  have lt0 (p : ℕ) (pm : p∈U) : t<p := (mem_filter.mp pm).2
  have ct : L.card ≤ (small P t).card := card_le_card_of_injOn f (fun p pm =>
    mem_filter.mpr ⟨(spec p (subL pm)).1,(mem_filter.mp pm).2⟩) (inj.mono subL)
  have lp : (∑p∈L,weight p) ≤ (small P t).card/(t:ℚ) := by
    calc ∑p∈L,weight p ≤ ∑_p∈L,1/(t:ℚ) := by
          apply sum_le_sum
          intro p pm
          have gt : t+1≤p := lt0 p (mem_sdiff.mp (subL pm)).1
          have rat : (t:ℚ)+1≤p := by exact_mod_cast gt
          exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0<t)) (by linarith)
         _ = (L.card:ℚ)/t := by simp [div_eq_mul_inv]
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast ct) (by positivity)
  have imageG : G.image f ⊆ U := by
    rintro r rm
    obtain ⟨p,pm,rfl⟩ := mem_image.mp rm
    exact mem_filter.mpr ⟨(spec p (subG pm)).1,by have := (mem_filter.mp pm).2;omega⟩
  have gp : 2*(∑p∈G,weight p) ≤ ∑p∈U,weight p := by
    rw [mul_sum]
    calc ∑p∈G,2*weight p ≤ ∑p∈G,weight (f p) := by
          apply sum_le_sum
          intro p pm
          obtain ⟨fp,_,sm⟩ := spec p (subG pm)
          have fp2 : (2:ℚ)<f p := by exact_mod_cast H.big (f p) fp
          have p2 : (2:ℚ)<p := by exact_mod_cast H.big p (subU (mem_sdiff.mp (subG pm)).1)
          have hh : (2:ℚ)*(f p)≤p+1 := by exact_mod_cast sm
          unfold weight
          rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
         _ = ∑r∈G.image f,weight r := (sum_image (inj.mono subG)).symm
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg imageG fun r ru _ => by
           have b : (2:ℚ)<r := by exact_mod_cast H.big r (subU ru)
           unfold weight; exact div_nonneg (by norm_num) (by linarith)
  have splitU : (∑p∈V,weight p)+(∑p∈A,weight p)=∑p∈U,weight p := sum_sdiff subA
  have splitV : (∑p∈L,weight p)+(∑p∈G,weight p)=∑p∈V,weight p :=
    sum_filter_add_sum_filter_not ..
  change (∑p∈U,weight p)≤2*((small P t).card/(t:ℚ)+∑p∈A,weight p)
  linarith only [gp,lp,splitU,splitV]

end FiveNoFive
