import FiveBinaryBlockWindow
import FiveBinaryFirstOddCost
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 3000000

theorem proper_block_abundance {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (da : d∣padicValNat 2 n) (hi : 1<d) : abundance (blockForest n S d)<3/2 := by
  classical
  let a:=padicValNat 2 n
  let T:=blockForest n S d
  let P:=ordinary n S
  have r:=D.residue
  have odd : Odd a:=Nat.odd_iff.mpr (by dsimp [a];omega)
  have d3 : 3∣2^a+1 := (OddFiveSeeds.odd_divisor_seed (b:=2) odd (one_dvd a))
  have om : 3∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,to_n (by decide : Nat.Prime 3) (by decide) (d3.trans (seed D)),D.perfect.2.ne'⟩,by decide,outside_actual D (by decide)⟩
  have first : block 1=3 := by norm_num [block,Polynomial.cyclotomic_two]
  have root : 3∈blockForest n S 1 := by
    exact mem_filter.mpr ⟨om,3,om,first ▸ dvd_refl _,Relation.ReflTransGen.refl⟩
  have miss : 3∉T := disjoint_left.mp (block_forests_disjoint D (one_dvd a) da hi.ne) root
  have inc : insert 3 T⊆P := insert_subset om (filter_subset _ _)
  have bound : abundance (insert 3 T)≤abundance P := by
    apply prod_le_prod_of_subset_of_one_le inc
    · intro _ _;positivity
    · intro q _ _;exact le_add_of_nonneg_right (by positivity)
  have stop:=bound.trans_lt (ordinary_abundance_lt_two D)
  unfold abundance at stop
  rw [prod_insert miss] at stop
  change (1+1/((3:ℕ):ℚ))*abundance T<2 at stop
  norm_num only [Nat.cast_ofNat,show (1+1/3:ℚ)=4/3 by norm_num] at stop
  change abundance T<3/2
  linarith

/-- The strict normalized lower bound forces all primes in a purely dyadic forest
above its binary scale, using integrality to exclude the immediately preceding integer. -/
private theorem prime_floor {r A F K : ℕ} (apos : 0<A) (kpos : 0<K)
    (near : 1-1/(A:ℚ)<(F:ℚ)/K) (below : F<K) (step : (r+1)*F≤r*K) : A≤r := by
  by_contra! small
  have a0 : (0:ℚ)<A := by exact_mod_cast apos
  have k0 : (0:ℚ)<K := by exact_mod_cast kpos
  have gap:= (lt_div_iff₀ k0).mp near
  have rat : ((A:ℚ)-1)*K<(A:ℚ)*F := by
    field_simp [a0.ne'] at gap
    linarith
  have span : (r+1)*(K-F)≤A*(K-F) := Nat.mul_le_mul_right _ (by omega)
  have sub : K-F+F=K := Nat.sub_add_cancel below.le
  have impossible : A*K < A*F+K := by
    exact_mod_cast (show (A:ℚ)*K<(A:ℚ)*F+K by linarith)
  nlinarith only [span,step,impossible,congrArg (fun z => r*z) sub,congrArg (fun z => A*z) sub,sub]

theorem nonsquarefree_paid {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (da : d∣padicValNat 2 n) (hi : 1<d) (nsf : ¬Squarefree d) :
    ∃s∈S,0<charge (blockForest n S d) s := by
  classical
  let T:=blockForest n S d
  let F:=block d
  let b:=scale d
  let k:=d.totient
  let j:=charge T 2
  have res:=D.residue
  have oddA:=Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)
  have od:=oddA.of_dvd_nat da
  have ⟨bp,eq,_⟩:=scale_profile (by omega : 0<d)
  have bd : b∣d:=⟨rad d,eq.symm⟩
  have bo:=od.of_dvd_nat bd
  have big : 3≤b := by
    have b1 : b≠1 := by
      intro h
      change b*rad d=d at eq
      rw [h,one_mul] at eq
      exact nsf (eq ▸ radical_squarefree d)
    have oddb:=Nat.odd_iff.mp bo
    change 0<b at bp
    omega
  have fd:=(block_dvd (by omega : 0<d)).trans (binary_lift D da)
  have fp : 0<F := Nat.pos_of_dvd_of_pos fd (Nat.succ_pos _)
  have fq : (0:ℚ)<F := by exact_mod_cast fp
  by_contra! unpaid
  have zeros : ∀s∈S,charge T s=0 := fun s m => Nat.eq_zero_of_le_zero (unpaid s m)
  have nn : 2∉S := fun m => ((D.repeated 2).mp m).2.1 rfl
  have pay : payment S T=2^j := by
    unfold payment
    rw [prod_insert nn,prod_eq_one (fun s m => by rw [zeros s m,pow_zero]),mul_one]
  have bounds:=payment_interval D fd
  change F≤payment S T ∧ payment S T<2*F ∧ _ at bounds
  rw [pay] at bounds
  have paid:=payment_scaled D fd
  change (payment S T:ℚ)=(F:ℚ)*abundance T at paid
  rw [pay,Nat.cast_pow,Nat.cast_ofNat] at paid
  have upper : (2:ℚ)^j<(F:ℚ)*(3/2) := paid.trans_lt (mul_lt_mul_of_pos_left (proper_block_abundance D da hi) fq)
  have Kpos : (0:ℚ)<2^k := by positivity
  have Apos : (0:ℚ)<2^b := by positivity
  have win:=block_window od big
  change (1<(F:ℚ)/2^k ∧ (F:ℚ)/2^k<4/3) ∨ (1-1/(2:ℚ)^b<(F:ℚ)/2^k ∧ 16/(2:ℚ)^b<21*(1-(F:ℚ)/2^k)) at win
  rcases win with ⟨lo,cap⟩|⟨lo,cap⟩
  · have more : 2^k<F := by exact_mod_cast (show (2:ℚ)^k<F by simpa only [one_mul] using (lt_div_iff₀ Kpos).mp lo)
    have jk : k<j := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (more.trans_le bounds.1)
    have double:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
    rw [pow_succ] at double
    have doub : (2:ℚ)^k*2≤2^j := by exact_mod_cast double
    have top:=(div_lt_iff₀ Kpos).mp cap
    linarith
  · have below : F<2^k := by
      have p : 0<16/(2:ℚ)^b := by positivity
      have lt : (F:ℚ)/2^k<1 := by linarith
      exact_mod_cast (show (F:ℚ)<2^k by simpa only [one_mul] using (div_lt_iff₀ Kpos).mp lt)
    have A8 : (8:ℚ)≤2^b := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) big
    have inv : 1/(2:ℚ)^b≤1/2 := (div_le_iff₀ Apos).mpr (by linarith)
    have near : 2^k<2*F := by
      have h:=(lt_div_iff₀ Kpos).mp (show (1/2:ℚ)<(F:ℚ)/2^k by linarith)
      exact_mod_cast (show (2:ℚ)^k<2*F by linarith)
    have jk : j=k := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with left|right
      · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤k by omega)
        rw [pow_succ] at h
        omega
      · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
        rw [pow_succ] at h
        omega
    have floor (r : ℕ) (rm : r∈T) : 2^b≤r := by
      have rr:=bounds.2.2 r rm
      change (r+1)*F≤r*payment S T at rr
      rw [pay,jk] at rr
      apply prime_floor (Nat.two_pow_pos b) (Nat.two_pow_pos k) _ below rr
      exact_mod_cast lo
    have density:=density_from_floor D fd jk big bo floor zeros
    have contradiction:=(div_lt_iff₀ Apos).mp cap
    linarith
end FiveSeedForest
#print axioms FiveSeedForest.proper_block_abundance
#print axioms FiveSeedForest.nonsquarefree_paid
