import OrdinaryUnitaryComponents
import OrdinaryChargeWindows
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
set_option maxHeartbeats 1500000

def eulerMass (T : Finset ℕ) : ℚ := ∏p∈T,(1+1/(p:ℚ))
def core607 : Finset ℕ := {3,5,7,19,31,223,607}
def core1783 : Finset ℕ := {3,5,7,19,31,223,991,1783}
def anchors : Finset ℕ := {3,7,31}

/-- The two smaller sets extracted from the alternatives in the published 257 support classification each
occupy enough mass to give the same local charge threshold outside the core. -/
theorem core_mass : (19989/10000 : ℚ)≤eulerMass core607 ∧ (19989/10000 : ℚ)≤eulerMass core1783 := by decide +kernel

theorem charge_off_core {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (div : l∣padicValNat 2 n/8) (away : l≠257) {C : Finset ℕ}
    (cs : C⊆ordinary n 257) (cm : (19989/10000:ℚ)≤eulerMass C)
    (sep : Disjoint C (descendants (ordinary n 257) (primeFactor l))) :
    888≤localCharge (descendants (ordinary n 257) (primeFactor l)) := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  let A : ℚ := 2^(8*l)
  let v := localCharge T
  let h := ∑p∈T,(p+1).factorization 2
  have pos (p : ℕ) : 1≤1+1/(p:ℚ) := le_add_of_nonneg_right (by positivity)
  have lower : 1≤eulerMass T := one_le_prod fun p _ => pos p
  have ordinarySub : ordinary n 257⊆components n := by
    intro p pm
    obtain ⟨mem,p2,pz⟩ := mem_filter.mp pm
    have ex := (simple_of_unique_repeated hn.2.ne' sole).2 p mem p2 pz
    exact mem_image.mpr ⟨p,mem,by simp only [component,ex,pow_one]⟩
  have allSub : C∪T⊆components n := (union_subset cs (filter_subset _ _)).trans ordinarySub
  have joint : eulerMass C*eulerMass T≤2 := by
    unfold eulerMass
    rw [←prod_union sep,←component_mass hn]
    exact prod_le_prod_of_subset_of_one_le allSub (by intros;positivity) (fun p _ _ => pos p)
  have bound : eulerMass T≤(20000/19989:ℚ) := by
    have m := mul_le_mul_of_nonneg_right cm (show 0≤eulerMass T by linarith)
    linarith
  have eq := actual_fibre_identity hn sole ha pr div away
  change (A+1)*eulerMass T=(2:ℚ)^h*257^(v+1) at eq
  have ge : (65536:ℚ)≤A := by
    have ll : 16≤8*l := by have := pr.two_le;omega
    exact (show (65536:ℚ)=(2:ℚ)^16 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) ll
  have strict : A<(2:ℚ)^h*257^(v+1) := by
    rw [←eq]
    have m := mul_le_mul_of_nonneg_left lower (show 0≤A+1 by linarith)
    linarith
  apply charge_ge_888 strict
  rw [←eq]
  have m := mul_le_mul_of_nonneg_left bound (show 0≤A+1 by linarith)
  change _ ≤ 5003/5000*A
  linarith

private theorem core_disjoint {C P : Finset ℕ} {F : ℕ} (hp : C=core607 ∨ C=core1783)
    (sup : C⊆P) (avoids : Disjoint anchors (descendants P F)) : Disjoint C (descendants P F) := by
  classical
  let T := descendants P F
  have absent (q : ℕ) (qa : q∈anchors) : q∉T := fun qt => disjoint_left.mp avoids qa qt
  have a3 := absent 3 (by decide)
  have a7 := absent 7 (by decide)
  have a31 := absent 31 (by decide)
  have supplies (p : ℕ) (pm : p∈core607 ∧ p∈core1783) : p∈P := by
    apply sup
    rcases hp with rfl|rfl
    · exact pm.1
    · exact pm.2
  have ex {p q : ℕ} (qP : q∈P) (notq : q∉T) (rd : q∣p+1) : p∉T :=
    fun pt => notq (descendant_closed pt qP rd)
  have a5 := ex (p:=5) (supplies 3 (by decide)) a3 (by decide)
  have a19 := ex (p:=19) (supplies 5 (by decide)) a5 (by decide)
  have a223 := ex (p:=223) (supplies 7 (by decide)) a7 (by decide)
  have a607 := ex (p:=607) (supplies 19 (by decide)) a19 (by decide)
  have a991 := ex (p:=991) (supplies 31 (by decide)) a31 (by decide)
  have a1783 := ex (p:=1783) (supplies 223 (by decide)) a223 (by decide)
  apply disjoint_left.mpr
  intro p pm pt
  change p∈T at pt
  rcases hp with rfl|rfl
  · simp only [core607,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  · simp only [core1783,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

/-- With the 257 support alternatives, every prime-index fibre avoiding
3, 7 and 31 incurs at least 888 units of local 257-adic charge. -/
theorem three_anchors_or_charge {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (div : l∣padicValNat 2 n/8) (away : l≠257)
    (support : core607⊆ordinary n 257 ∨ core1783⊆ordinary n 257) :
    let T := descendants (ordinary n 257) (primeFactor l)
    (anchors∩T).Nonempty ∨ 888≤localCharge T := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  by_cases hit : (anchors∩T).Nonempty
  · exact Or.inl hit
  have sep : Disjoint anchors T := disjoint_left.mpr fun p pm pt => hit ⟨p,mem_inter.mpr ⟨pm,pt⟩⟩
  refine Or.inr ?_
  rcases support with a|c
  · exact charge_off_core hn sole ha pr div away a core_mass.1 (core_disjoint (Or.inl rfl) a sep)
  · exact charge_off_core hn sole ha pr div away c core_mass.2 (core_disjoint (Or.inr rfl) c sep)

#print axioms three_anchors_or_charge
end OrdinaryDyadicSupport
