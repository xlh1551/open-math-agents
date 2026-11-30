import FiveBinaryForestCharges
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset Polynomial
set_option maxHeartbeats 2000000

private theorem twice_divisors {a : ℕ} (odd : Odd a) :
    (2*a).divisors \ a.divisors=a.divisors.image (fun d => 2*d) := by
  have pos : 0<a := by obtain ⟨k,h⟩:=odd;omega
  ext x
  constructor
  · intro m
    obtain ⟨large,miss⟩:=mem_sdiff.mp m
    have dv:=Nat.dvd_of_mem_divisors large
    have even : 2∣x := by
      by_contra no
      have co:=Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : x%2=1))
      exact miss (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_left dv,pos.ne'⟩)
    obtain ⟨b,rfl⟩:=even
    exact mem_image.mpr ⟨b,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv,pos.ne'⟩,rfl⟩
  · intro m
    obtain ⟨b,mem,rfl⟩:=mem_image.mp m
    have ba:=Nat.dvd_of_mem_divisors mem
    refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 ba,by omega⟩,?_⟩
    intro bad
    have two:=(dvd_mul_right (2:ℕ) b).trans (Nat.dvd_of_mem_divisors bad)
    have r:=Nat.odd_iff.mp odd
    omega

theorem block_product {a : ℕ} (odd : Odd a) : (∏d∈a.divisors,block d)=2^a+1 := by
  have pos : 0<a := by obtain ⟨k,h⟩:=odd;omega
  have pol:=X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ (dvd_mul_left a 2) (by omega : 2*a≠0)
  rw [twice_divisors odd,prod_image (fun x _ y _ (h : 2*x=2*y) => by omega)] at pol
  have e:=congrArg (fun f : ℤ[X] => f.eval 2) pol
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at e
  have exp : (2:ℤ)^(2*a)=(2^a)^2 := by rw [Nat.mul_comm,pow_mul]
  rw [exp] at e
  have nz : (2:ℤ)^a-1≠0 := by
    have z:=one_lt_pow₀ (show (1:ℤ)<2 by decide) pos.ne'
    omega
  have fac : ((2:ℤ)^a-1)*((2:ℤ)^a+1)=(2^a)^2-1 := by ring
  have equal:=mul_left_cancel₀ nz (e.trans fac.symm)
  have each (d : ℕ) : (block d:ℤ)=(cyclotomic (2*d) ℤ).eval 2 := by
    exact Int.natAbs_of_nonneg (cyclotomic_pos' _ (by decide : (1:ℤ)<2)).le
  exact_mod_cast (show (∏d∈a.divisors,(block d:ℤ))=2^a+1 by simpa only [each] using equal)

private theorem forest_product_union {P J : Finset ℕ} (F : ℕ → ℕ) (pr : ∀q∈P,q.Prime) :
    forest P (∏d∈J,F d)=J.biUnion (fun d => forest P (F d)) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty,biUnion_empty]
    apply eq_empty_iff_forall_notMem.mpr
    intro q m
    obtain ⟨_,r,rm,one,_⟩:=mem_filter.mp m
    exact (pr r rm).not_dvd_one one
  | @insert d J hd ih =>
    rw [prod_insert hd,forest_union pr,biUnion_insert,ih]

/-- Every descendant of a binary prime belongs to the forest of exactly one divisor of a. -/
theorem all_block_forests {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    let a:=padicValNat 2 n
    forest (ordinary n S) (2^a+1)=a.divisors.biUnion (blockForest n S) := by
  intro a
  have res:=D.residue
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp [a];omega)
  rw [←block_product odd]
  exact forest_product_union block (fun _ m => Nat.prime_of_mem_primeFactors (mem_filter.mp m).1)

theorem exact_block_charges {n s : ℕ} {S : Finset ℕ} (D : Data n S) :
    let a:=padicValNat 2 n
    charge (forest (ordinary n S) (2^a+1)) s=∑d∈a.divisors,charge (blockForest n S d) s := by
  classical
  intro a
  have dis : Set.PairwiseDisjoint (↑a.divisors) (blockForest n S) :=
    fun i im j jm ne => block_forests_disjoint D (Nat.dvd_of_mem_divisors im) (Nat.dvd_of_mem_divisors jm) ne
  have split:=all_block_forests D
  change forest (ordinary n S) (2^a+1)=a.divisors.biUnion (blockForest n S) at split
  have charge_sum (U : Finset ℕ) : charge U s=∑r∈U,(r+1).factorization s :=
    Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)
  simp only [split,charge_sum,sum_biUnion dis]
end FiveSeedForest
#print axioms FiveSeedForest.block_product
#print axioms FiveSeedForest.all_block_forests
#print axioms FiveSeedForest.exact_block_charges
