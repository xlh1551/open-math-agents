import OrdinaryIndexFamily
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Both endpoints of a supply edge have the same membership in a canonical
binary fibre. The reverse implication uses the absence of a second supplier. -/
theorem fibre_edge_iff {n l p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (dl : l∣padicValNat 2 n/8) (away : l≠257)
    (pm : p∈ordinary n 257) (qm : q∈ordinary n 257) (qd : q∣p+1) :
    let T := descendants (ordinary n 257) (primeFactor l)
    p∈T ↔ q∈T := by
  classical
  let P := ordinary n 257
  let F := primeFactor l
  let T := descendants P F
  refine ⟨fun mp => descendant_closed mp qm qd,?_⟩
  intro mp
  obtain ⟨zn,simple⟩ := simple_of_unique_repeated hn.2.ne' sole
  obtain ⟨_,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),zn,hn.2.ne'⟩)
    (by decide) simple
  have sets : (n.primeFactors.erase 2).filter (fun r => r∉({257}:Finset ℕ))=P := by
    ext s;simp only [P,ordinary,mem_filter,mem_erase,mem_singleton];tauto
  rw [sets,Nat.factorization_def n Nat.prime_two] at bal
  have core (b : ℕ) (pp : b.Prime) (d : b∣257^n.factorization 257) : b∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 257)).mp (pp.dvd_of_dvd_pow d))
  have simpleP (b : ℕ) (bm : b∈P) : b.Prime ∧ b≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp bm).1,(mem_filter.mp bm).2.1⟩
  obtain ⟨_,_,own,noParent,_⟩ := OrdinaryDyadicReference.OriginalSupply.facts simpleP core bal
  have nonq : q∉({257}:Finset ℕ) := fun m => (mem_filter.mp qm).2.2 (mem_singleton.mp m)
  have odd : Odd (padicValNat 2 n/8) := ⟨padicValNat 2 n/16,by omega⟩
  have dF := (prime_factor_arithmetic pr odd dl away).2.1
  rw [show 8*(padicValNat 2 n/8)=padicValNat 2 n by omega] at dF
  obtain ⟨_,r,rm,rf,path⟩ := mem_filter.mp mp
  cases path with
  | refl =>
    exact (noParent _ (simpleP q qm).1 (simpleP q qm).2 nonq (rf.trans dF) p pm qd).elim
  | tail prev edge =>
    have eq := own _ (simpleP q qm).1 (simpleP q qm).2 nonq _ edge.1 p pm edge.2.2 qd
    subst p
    exact mem_filter.mpr ⟨edge.1,r,rm,rf,prev⟩

def blockOptions (C : Finset ℕ) := C.powerset.filter (fun S =>
  ∀ p∈C,∀ q∈C, q∣p+1 → (p∈S ↔ q∈S))

theorem actual_block_option {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (dl : l∣padicValNat 2 n/8) (away : l≠257)
    {C : Finset ℕ} (cs : C⊆ordinary n 257) :
    C∩descendants (ordinary n 257) (primeFactor l) ∈ blockOptions C := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left ..),?_⟩
  intro p pm q qm rd
  simp only [mem_inter,pm,qm,true_and]
  exact fibre_edge_iff hn sole ha pr dl away (cs pm) (cs qm) rd

theorem mass_le_of_subset {S T : Finset ℕ} (sub : S⊆T) : eulerMass S≤eulerMass T :=
  prod_le_prod_of_subset_of_one_le sub (by intros;positivity)
    (fun p _ _ => le_add_of_nonneg_right (by positivity))

/-- The same dyadic value falls into a local interval specified by precisely
which of the mandatory components lie in the prime-index fibre. -/
theorem actual_block_window {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (dl : l∣padicValNat 2 n/8) (away : l≠257) {C : Finset ℕ} (cs : C⊆ordinary n 257) :
    let T := descendants (ordinary n 257) (primeFactor l)
    let S := C∩T
    let w := localCharge T+1
    ∃j : ℕ,eulerMass S*(2:ℚ)^j < (257/256:ℚ)^w ∧
      (257/256:ℚ)^w ≤ ((1+1/65536)*2/eulerMass (C \ S))*(2:ℚ)^j := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  let S := C∩T
  let A : ℚ := 2^(8*l)
  let w := localCharge T+1
  let t := (∑p∈T,(p+1).factorization 2)+8*w
  let G : ℚ := (257/256)^w
  let U := (1+1/65536:ℚ)*2/eulerMass (C \ S)
  have one (Z : Finset ℕ) : 1≤eulerMass Z := one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have ord : ordinary n 257⊆components n := by
    intro p pm
    obtain ⟨mem,p2,pz⟩ := mem_filter.mp pm
    have ex := (simple_of_unique_repeated hn.2.ne' sole).2 p mem p2 pz
    exact mem_image.mpr ⟨p,mem,by simp only [component,ex,pow_one]⟩
  have outside : C \ S ⊆ ordinary n 257 := sdiff_subset.trans cs
  have joint : eulerMass (C \ S)*eulerMass T≤2 := by
    unfold eulerMass
    have dis : Disjoint (C \ S) T := disjoint_left.mpr fun p pm tm =>
      (mem_sdiff.mp pm).2 (mem_inter.mpr ⟨(mem_sdiff.mp pm).1,tm⟩)
    rw [←prod_union dis,←component_mass hn]
    exact mass_le_of_subset ((union_subset outside (filter_subset _ _)).trans ord)
  have base := actual_fibre_identity hn sole ha pr dl away
  have eq : (A+1)*eulerMass T=(2:ℚ)^t*G := by
    dsimp only [t,G]
    rw [pow_add,pow_mul,mul_assoc,←mul_pow,show (2:ℚ)^8*(257/256)=257 by norm_num]
    exact base
  have lowA : 65536≤A := by
    have ll : 16≤8*l := by have := pr.two_le;omega
    exact (show (65536:ℚ)=(2:ℚ)^16 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) ll
  have lM := mass_le_of_subset (inter_subset_right (s₁:=C) (s₂:=T))
  have low : A*eulerMass S<(2:ℚ)^t*G := by
    rw [←eq]
    have h := mul_le_mul_of_nonneg_left lM (show 0≤A by linarith)
    change A*eulerMass S≤_ at h
    linarith [one T]
  have cp : 0<eulerMass (C \ S) := by linarith [one (C \ S)]
  have high : (2:ℚ)^t*G≤U*A := by
    have m := mul_le_mul_of_nonneg_left joint (show 0≤A+1 by linarith)
    rw [←eq]
    dsimp only [U]
    rw [div_mul_eq_mul_div,le_div_iff₀ cp]
    nlinarith only [m,lowA]
  have cu : U≤(1+1/65536:ℚ)*2 := div_le_self (by norm_num) (one _)
  have g0 : (257/256:ℚ)≤G := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤257/256) (show 1≤w by dsimp [w];omega)
  have tsmall : t≤8*l := by
    by_contra! fail
    have ex := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 8*l+1≤t by omega)
    rw [pow_succ] at ex
    change A*2≤_ at ex
    have gg := mul_le_mul ex g0 (by norm_num) (by positivity : 0≤(2:ℚ)^t)
    have hh := mul_le_mul_of_nonneg_right cu (show 0≤A by linarith)
    nlinarith only [gg,hh,high,lowA]
  let j := 8*l-t
  have split : A=(2:ℚ)^t*2^j := by dsimp only [A,j];rw [←pow_add];congr 1;omega
  rw [split] at low high
  refine ⟨j,(mul_lt_mul_iff_right₀ (by positivity : 0<(2:ℚ)^t)).mp ?_,
    (mul_le_mul_iff_right₀ (by positivity : 0<(2:ℚ)^t)).mp ?_⟩
  · linarith only [low]
  · change (2:ℚ)^t*G≤2^t*(U*2^j)
    linarith only [high]

#print axioms actual_block_window
end OrdinaryDyadicSupport
