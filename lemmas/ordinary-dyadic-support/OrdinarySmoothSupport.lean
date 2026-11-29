import OrdinaryDyadicSupport
import Mathlib.Data.Fintype.Card
namespace OrdinaryDyadicSupport
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
set_option maxHeartbeats 1200000

/-- No bound on the valuations of the exceptional primes is required. -/
structure SmoothData (P B : Finset ℕ) : Prop where
  bases : ∀b∈B,2≤b
  big : ∀p∈P,2<p
  next : ∀p∈P,(p+1).primeFactors⊆B ∨ ∃r∈P,r∣p+1 ∧ 2*r≤p+1
  unique : ∀p∈P, ∀q∈P, ∀r∈P, r∣p+1 → r∣q+1 → p=q

private noncomputable def smoothBox (B : Finset ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (univ : Finset (B → Fin (j+3))).image (fun f => (∏ b : B, (b:ℕ)^((f b):ℕ))-1)

private theorem mem_smoothBox {B : Finset ℕ} {j p : ℕ} (base : ∀b∈B,2≤b)
    (le : p≤2^j+1) (supp : (p+1).primeFactors⊆B) : p∈smoothBox B j := by
  classical
  have sm : p+1 ≤ 2^(j+2) := by
    rw [pow_add]
    have := Nat.two_pow_pos j
    norm_num
    omega
  let f (b : B) : Fin (j+3) :=
    ⟨(p+1).factorization b, Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow
      (sm.trans (Nat.pow_le_pow_left (base b b.property) _)))⟩
  apply mem_image.mpr
  refine ⟨f,mem_univ _,?_⟩
  have eq : p+1=∏b∈B,b^(p+1).factorization b := by
    refine (Nat.prod_primeFactors_pow_factorization (n:=p+1) (by omega)).trans ?_
    apply Finset.prod_subset supp
    intro b bh nb
    have z : (p+1).factorization b=0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using nb)
    simp [z]
  change (∏b : B,(b:ℕ)^(p+1).factorization b)-1=p
  rw [Finset.prod_coe_sort (s:=B) (f:=fun b : ℕ => b^(p+1).factorization b),←eq]
  omega

theorem smooth_count {P B : Finset ℕ} (H : SmoothData P B) (j : ℕ) :
    (below P j).card ≤ j*((j+3)^B.card+j+2) := by
  classical
  let Q := below P j
  let A := smoothBox B j
  let C := Q∩A
  have localData : Data Q C := by
    constructor
    · exact fun p pm => H.big p (mem_filter.mp pm).1
    · intro p pm nc
      obtain ⟨ps,le⟩ := mem_filter.mp pm
      rcases H.next p ps with smooth|⟨r,rp,rd,lr⟩
      · exact (nc (mem_inter.mpr ⟨pm,mem_smoothBox H.bases le smooth⟩)).elim
      · exact Or.inr ⟨r,mem_filter.mpr ⟨rp,by omega⟩,rd,lr⟩
    · exact fun p pm q qm r rm => H.unique p (mem_filter.mp pm).1 q (mem_filter.mp qm).1 r (mem_filter.mp rm).1
  have twice : below Q j=Q := by ext p;simp [Q,below]
  have sz := dyadic_count localData j
  rw [twice] at sz
  have ct : C.card≤(j+3)^B.card := by
    have a : A.card≤(univ : Finset (B → Fin (j+3))).card := card_image_le
    exact (card_le_card (inter_subset_right (s₁:=Q) (s₂:=A))).trans (by simpa using a)
  exact sz.trans (Nat.mul_le_mul_left _ (by omega))

/-- The smooth-support hypotheses follow directly from the unitary product for
any set of odd prime factors occurring to exponent one. -/
theorem smooth_actual {n : ℕ} {P B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ordinaryP : ∀p∈P,p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1)
    (bases : ∀b∈B,2≤b) (two : 2∈B) (cover : n.primeFactors⊆P∪B) : SmoothData P B := by
  classical
  have shifts (p : ℕ) (pm : p∈P) : p+1∣2*n := by
    obtain ⟨mem,p2,e⟩ := ordinaryP p pm
    have dv := dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) mem
    rwa [prod_eq_two_mul hn,e,pow_one,Nat.add_comm 1] at dv
  refine ⟨bases,?_,?_,?_⟩
  · intro p pm
    obtain ⟨mem,p2,_⟩ := ordinaryP p pm
    have := (Nat.prime_of_mem_primeFactors mem).two_le
    omega
  · intro p pm
    by_cases s : (p+1).primeFactors⊆B
    · exact Or.inl s
    rcases Finset.not_subset.mp s with ⟨r,rm,out⟩
    have pr := Nat.prime_of_mem_primeFactors rm
    have rd := Nat.dvd_of_mem_primeFactors rm
    have r2 : r≠2 := fun eq => out (eq ▸ two)
    have rn := (pr.dvd_mul.mp (rd.trans (shifts p pm))).resolve_left (fun d =>
      r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
    have rp := (mem_union.mp (cover (Nat.mem_primeFactors.mpr ⟨pr,rn,hn.2.ne'⟩))).resolve_right out
    obtain ⟨mem,p2,_⟩ := ordinaryP p pm
    have even := (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2
    have both := (Nat.coprime_two_left.mpr (pr.odd_of_ne_two r2)).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp even.add_one) rd
    exact Or.inr ⟨r,rp,rd,Nat.le_of_dvd (Nat.succ_pos _) both⟩
  · intro p pm q qm r rm rd sd
    obtain ⟨rmem,r2,re⟩ := ordinaryP r rm
    have rp := Nat.prime_of_mem_primeFactors rmem
    let f (x : ℕ) := (1+x^n.factorization x).factorization r
    have S := congrArg (fun a : ℕ => a.factorization r) (prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (fun p _ => by positivity),Nat.factorization_mul
      (by decide) hn.2.ne',Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
      (fun dv => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)),zero_add,re] at S
    change ∑x∈n.primeFactors,f x=1 at S
    have one (b : ℕ) (bm : b∈P) (d : r∣b+1) : 1≤f b := by
      simp only [f,(ordinaryP b bm).2.2,pow_one,Nat.add_comm 1]
      exact rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    by_contra ne
    have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (ordinaryP p pm).1 (ordinaryP q qm).1
    have over := sum_le_sum_of_subset_of_nonneg (f:=f) sub (by intros;omega)
    rw [sum_pair ne,S] at over
    have := one p pm rd
    have := one q qm sd
    omega

#print axioms smooth_count
#print axioms smooth_actual
end OrdinaryDyadicSupport
