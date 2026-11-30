import FiveBinaryEveryQuotient
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 2500000

theorem ordinary_abundance_lt_two {n : ℕ} {S : Finset ℕ} (D : Data n S) : abundance (ordinary n S)<2 := by
  have r : (1:ℚ)≤∏p∈S,(1+1/(p:ℚ)^n.factorization p) :=
    one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have b : (1:ℚ)<1+1/(2:ℚ)^padicValNat 2 n := by
    have : (0:ℚ)<1/(2:ℚ)^padicValNat 2 n := by positivity
    linarith
  have p : 0<abundance (ordinary n S) := prod_pos (fun _ _ => by positivity)
  have lt:=mul_lt_mul_of_pos_right (b.trans_le (le_mul_of_one_le_right (by linarith) r)) p
  simpa only [one_mul,abundance_identity D] using lt

/-- A purely dyadic first quotient would need every ordinary prime r ≤ 2^c other
than 3 in its own forest. Even one omitted ordinary prime makes its abundance too small. -/
theorem first_quotient_exhausts {n c r : ℕ} {S : Finset ℕ} (D : Data n S)
    (ca : c∣padicValNat 2 n) (lower : 1<c) (ord : r∈ordinary n S) (other : r≠3)
    (small : r≤2^c) (unpaid : ∀s∈S,charge (forest (ordinary n S) ((2^c+1)/3)) s=0) :
    r∈forest (ordinary n S) ((2^c+1)/3) := by
  classical
  let F:=(2^c+1)/3
  let T:=forest (ordinary n S) F
  let P:=ordinary n S
  have sub : T⊆P:=filter_subset _ _
  have res:=D.residue
  have co:=(Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)).of_dvd_nat ca
  have dc : 3∣2^c+1 := by exact (OddFiveSeeds.odd_divisor_seed (b:=2) co (one_dvd c))
  have eq : 3*F=2^c+1 := Nat.mul_div_cancel' dc
  have full:=binary_lift D ca
  have seed3:=dc.trans full
  have seedF : F∣2^(padicValNat 2 n)+1 := (show F∣2^c+1 from eq ▸ dvd_mul_left _ _).trans full
  have pr3 : Nat.Prime 3:=by decide
  have om3 : 3∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr3,to_n pr3 (by decide) (seed3.trans (seed D)),D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have fm3 : 3∈forest P 3 := mem_filter.mpr ⟨om3,3,om3,dvd_refl _,Relation.ReflTransGen.refl⟩
  have sf : Squarefree (3*F) := eq ▸ (seed_squarefree D).squarefree_of_dvd full
  have not3 : 3∉T := disjoint_left.mp (disjoint_forests D seed3 seedF (Nat.coprime_of_squarefree_mul sf)) fm3
  have power : (2:ℕ)*2^(c-1)=2^c := by rw [←pow_succ'];congr 1;omega
  have src : (2+1)*F=2*2^(c-1)+1 := by rw [power];exact eq
  have dy:=(dyadic_gap D seedF src (by decide) (by omega) unpaid).1
  have no2 : 2∉S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have pay : payment S T=2^(c-1) := by
    unfold payment
    rw [prod_insert no2,prod_eq_one (fun s m => by rw [unpaid s m,pow_zero]),mul_one,dy]
  have scaled:=payment_scaled D seedF
  change (payment S T:ℚ)=(F:ℚ)*abundance T at scaled
  rw [pay,Nat.cast_pow,Nat.cast_ofNat] at scaled
  by_contra miss
  have ne : r∉insert 3 T := by simpa only [mem_insert,not_or] using And.intro other miss
  have incl : insert r (insert 3 T)⊆P := insert_subset ord (insert_subset om3 sub)
  have bound : abundance (insert r (insert 3 T))≤abundance P := by
    apply prod_le_prod_of_subset_of_one_le incl
    · intro _ _;positivity
    · intro q _ _
      have : (0:ℚ)≤1/(q:ℚ) := by positivity
      linarith
  unfold abundance at bound
  rw [prod_insert ne,prod_insert not3] at bound
  change (1+1/(r:ℚ))*((1+1/((3:ℕ):ℚ))*abundance T) ≤ abundance P at bound
  norm_num only [Nat.cast_ofNat,show (1+1/3:ℚ)=4/3 by norm_num] at bound
  have total:=bound.trans_lt (ordinary_abundance_lt_two D)
  have rpos : (0:ℚ)<r := by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1).pos
  have fa : (0:ℚ)<F := by exact_mod_cast Nat.pos_of_dvd_of_pos seedF (Nat.succ_pos _)
  have e : (3:ℚ)*F=2*(2:ℚ)^(c-1)+1 := by exact_mod_cast src
  have cap : (r:ℚ)≤2*(2:ℚ)^(c-1) := by exact_mod_cast (power ▸ small)
  have integral : ((r:ℚ)+1)*4*abundance T < (r:ℚ)*3*2 := by
    field_simp [rpos.ne'] at total
    linarith
  have mul:=mul_lt_mul_of_pos_right integral fa
  nlinarith only [mul, congrArg (fun x : ℚ => x*(r:ℚ)) scaled,scaled,
    congrArg (fun x : ℚ => x*(r:ℚ)) e,cap]

theorem first_quotient_paid {n c : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ca : c∣padicValNat 2 n) (lo : 1<c) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/3)) s := by
  classical
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd lo.ne'
  have modp:=index_one_mod_six D pp (pd.trans ca)
  have pl:=pp.two_le
  have pc:=Nat.le_of_dvd (by omega : 0<c) pd
  have seven : 7≤c := by omega
  have q37:=(ten_forced D big h13).2.1
  have op : 37∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,q37,D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have s19 : 19∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  by_contra! no
  let T:=forest (ordinary n S) ((2^c+1)/3)
  have q : 37∈T := first_quotient_exhausts D ca lo op (by decide)
    (le_trans (by decide : 37≤2^7) (Nat.pow_le_pow_right (by decide) seven))
    (fun s m => Nat.eq_zero_of_le_zero (no s m))
  have div : 19∣shiftProduct T := (by decide : 19∣37+1).trans (dvd_prod_of_mem (fun r : ℕ => r+1) q)
  have nonzero : shiftProduct T≠0 := (prod_pos fun r (_ : r∈T) => Nat.succ_pos r).ne'
  exact (Nat.not_lt.mpr (no 19 s19)) ((by decide : Nat.Prime 19).factorization_pos_of_dvd nonzero div)
end FiveSeedForest
#print axioms FiveSeedForest.first_quotient_exhausts
#print axioms FiveSeedForest.first_quotient_paid
