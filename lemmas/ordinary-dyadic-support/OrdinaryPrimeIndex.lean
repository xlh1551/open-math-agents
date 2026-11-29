import OrdinaryCanonicalSource
import OrdinaryDyadicSupport
import Mathlib.NumberTheory.Multiplicity

namespace OrdinaryDyadicSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants euler_mass)

theorem valuation_capacity {n z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (one : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) (rp : r.Prime) (r2 : r≠2)
    {T : Finset ℕ} (sub : T⊆ordinary n z) :
    ∑p∈T,(p+1).factorization r ≤ n.factorization r := by
  let f (p : ℕ) := (1+p^n.factorization p).factorization r
  have S := congrArg (fun a : ℕ => a.factorization r) (prod_eq_two_mul h)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun dv => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)),zero_add] at S
  change ∑p∈n.primeFactors, f p=n.factorization r at S
  rw [←S]
  have full : T⊆n.primeFactors := fun p pm => (mem_filter.mp (sub pm)).1
  calc _ = ∑p∈T,f p := by
         apply sum_congr rfl
         intro p pm
         obtain ⟨mem,p2,pz⟩ := mem_filter.mp (sub pm)
         have exp := (simple_of_unique_repeated h.2.ne' one).2 p mem p2 pz
         simp only [f,exp,pow_one,Nat.add_comm 1]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg full (by intros;omega)

def primeFactor (l : ℕ) := (256^l+1)/257

theorem prime_factor_arithmetic {l m : ℕ} (pr : l.Prime) (odd : Odd m) (div : l∣m)
    (l257 : l≠257) :
    257*primeFactor l=2^(8*l)+1 ∧ primeFactor l∣2^(8*m)+1 ∧
    ¬2∣primeFactor l ∧ ¬257∣primeFactor l := by
  obtain ⟨u,rfl⟩ := div
  have lo := (Nat.odd_mul.mp odd).1
  have uo := (Nat.odd_mul.mp odd).2
  have a : 257∣256^l+1 := by simpa only [one_pow] using lo.nat_add_dvd_pow_add_pow 256 1
  have b : 256^l+1 ∣ 256^(l*u)+1 := by
    simpa only [one_pow,←pow_mul] using uo.nat_add_dvd_pow_add_pow (256^l) 1
  have eq : 257*primeFactor l = 256^l+1 := Nat.mul_div_cancel' a
  have nz : primeFactor l≠0 := by intro z;have hh : 0<256^l+1 := Nat.succ_pos _;rw [←eq,z,mul_zero] at hh;exact (Nat.lt_irrefl 0) hh
  have t2 : ¬2∣256^l+1 := fun hd => by
    have v : 2∣256^l := (dvd_pow_self 256 pr.ne_zero) |> Dvd.dvd.trans (by decide : 2∣256)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right v).mpr hd)
  have p257 : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨p257⟩
  have lift := padicValNat.pow_add_pow (x:=256) (y:=1) (p:=257)
    (p257.odd_of_ne_two (by decide)) (by decide) (by decide) lo
  simp only [one_pow] at lift
  have nq : ¬257∣l := fun dv => l257 ((Nat.prime_dvd_prime_iff_eq p257 pr).mp dv).symm
  rw [←eq,padicValNat.mul (by decide) nz,padicValNat.eq_zero_of_not_dvd nq] at lift
  have q0 : padicValNat 257 (primeFactor l)=0 := by change padicValNat 257 257 + _ = padicValNat 257 257 + 0 at lift;omega
  have primeDiv : primeFactor l ∣ 256^l+1 := eq ▸ dvd_mul_left _ _
  simp only [pow_mul (2:ℕ) 8,show (2:ℕ)^8=256 by decide]
  exact ⟨eq,primeDiv.trans b,fun hd => t2 (hd.trans primeDiv),
    fun hd => ((dvd_iff_padicValNat_ne_zero nz).mp hd) q0⟩

theorem actual_fibre_identity {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (div : l∣padicValNat 2 n/8) (away : l≠257) :
    let T := descendants (ordinary n 257) (primeFactor l)
    let h := ∑p∈T,(p+1).factorization 2
    let v := ∑p∈T,(p+1).factorization 257
    ((2:ℚ)^(8*l)+1)*(∏p∈T,(1+1/(p:ℚ)))=2^h*257^(v+1) := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  obtain ⟨zn,simples⟩ := simple_of_unique_repeated hn.2.ne' sole
  obtain ⟨_,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),zn,hn.2.ne'⟩)
    (by decide) simples
  have sets : (n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))=ordinary n 257 := by
    ext p
    simp only [ordinary,mem_filter,mem_erase,mem_singleton]
    tauto
  rw [sets,Nat.factorization_def n Nat.prime_two] at bal
  have hP (p : ℕ) (pm : p∈ordinary n 257) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1,(mem_filter.mp pm).2⟩
  have mOdd : Odd (padicValNat 2 n/8) := ⟨padicValNat 2 n/16,by omega⟩
  obtain ⟨ae,ad,a2,az⟩ := prime_factor_arithmetic pr mOdd div away
  rw [show 8*(padicValNat 2 n/8)=padicValNat 2 n by omega] at ad
  have mass := euler_mass hP bal ad a2 az
  have sub : T⊆ordinary n 257 := filter_subset _ _
  have repl : (∏p∈T,(1+1/(p:ℚ)))=∏p∈T,((p:ℚ)+1)/(p:ℚ) := by
    apply prod_congr rfl
    intro p pm
    have pn : (p:ℚ)≠0 := by exact_mod_cast (hP p (sub pm)).1.ne_zero
    field_simp
  have nz : (primeFactor l:ℚ)≠0 := by exact_mod_cast (fun z => a2 (z ▸ dvd_zero 2) : primeFactor l≠0)
  have aeQ : (257:ℚ)*(primeFactor l:ℚ)=2^(8*l)+1 := by exact_mod_cast ae
  change _ * (∏p∈T,(1+1/(p:ℚ))) = _
  rw [←aeQ,repl,mass,pow_succ (257:ℚ)]
  field_simp

#print axioms actual_fibre_identity
end OrdinaryDyadicSupport
