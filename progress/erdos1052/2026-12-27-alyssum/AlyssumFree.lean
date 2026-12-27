import AlyssumBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {D Z k : ℕ} {S : Finset ℕ}

def AlyClosed (S : Finset ℕ) : Prop :=
  ∀ n∈S, 0<n ∧ ∀ m : ℕ, 0<m → m∣n → m∈S

-- On any finite set closed under positive divisors, multiples of k account
-- for at most a 1/k fraction of the harmonic sum.
theorem aly_multiple (closed : AlyClosed S) (kp : 0<k) :
    ∑ n∈S.filter (fun n => k∣n),(1:ℚ)/n ≤ (1/(k:ℚ))*∑ n∈S,(1:ℚ)/n := by
  have sub : S.filter (fun n => k∣n) ⊆ S.image (fun m => k*m) := by
    intro n hn
    obtain ⟨mem,m,rfl⟩ := mem_filter.mp hn
    have good := closed _ mem
    have mp : 0<m := by
      by_contra! bad
      have := good.1
      rw [show m=0 by omega,mul_zero] at this
      omega
    exact mem_image.mpr ⟨m,good.2 _ mp (dvd_mul_left _ _),rfl⟩
  have inj : Function.Injective (fun m => k*m) := fun _ _ eq => Nat.eq_of_mul_eq_mul_left kp eq
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (1:ℚ)/n) sub
    (fun _ _ _ => by positivity)).trans
  rw [sum_image inj.injOn,mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  rw [Nat.cast_mul,div_mul_div_comm,one_mul]

theorem aly_closed (D Z : ℕ) : AlyClosed (alyFree D Z) := by
  intro n hn
  obtain ⟨np,nd,co⟩ := aly_free_mem hn
  refine ⟨np,?_⟩
  intro m mp dv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,(Nat.le_of_dvd np dv).trans nd⟩,co.of_dvd_left dv⟩

noncomputable def alyOmit (D : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun n => ∀ p∈S, ¬p∣n

theorem aly_omit_closed (D : ℕ) (S : Finset ℕ) : AlyClosed (alyOmit D S) := by
  intro n hn
  obtain ⟨b,ok⟩ := mem_filter.mp hn
  obtain ⟨np,nd⟩ := mem_Icc.mp b
  refine ⟨np,?_⟩
  intro m mp dv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,(Nat.le_of_dvd np dv).trans nd⟩,
    fun p hp pm => ok p hp (pm.trans dv)⟩

theorem aly_sift (D : ℕ) (S : Finset ℕ) (pr : ∀ p∈S,Nat.Prime p) :
    alyH D*(∏ p∈S,(1-(1:ℚ)/p)) ≤ ∑ n∈alyOmit D S,(1:ℚ)/n := by
  induction S using Finset.induction_on with
  | empty => simp [alyOmit,alyH]
  | @insert p S hp ih =>
    have pp := pr p (mem_insert_self _ _)
    have prior := ih (fun q hq => pr q (mem_insert_of_mem hq))
    have cost := aly_multiple (aly_omit_closed D S) pp.pos
    have split := sum_filter_add_sum_filter_not (alyOmit D S) (fun n => p∣n)
      (fun n => (1:ℚ)/n)
    have eq : alyOmit D (insert p S)=(alyOmit D S).filter (fun n => ¬p∣n) := by
      ext n
      simp only [alyOmit,mem_filter,forall_mem_insert]
      tauto
    have low : (1:ℚ)≤p := by exact_mod_cast pp.pos
    have nn : (0:ℚ)≤1-1/p := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) low
      |>.trans (by norm_num))
    rw [prod_insert hp,eq,mul_comm (1-1/(p:ℚ)),←mul_assoc]
    apply (mul_le_mul_of_nonneg_right prior nn).trans
    linarith only [cost,split]

theorem aly_free_mass (D : ℕ) (zp : 0<Z) :
    alyH D*alyEuler Z ≤ ∑ n∈alyFree D Z,(1:ℚ)/n := by
  have eq : alyFree D Z=alyOmit D Z.primeFactors := by
    ext n
    simp only [alyFree,alyOmit,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro co p hp dv
      exact (Nat.prime_of_mem_primeFactors hp).ne_one
        (Nat.eq_one_of_dvd_coprimes co dv (Nat.dvd_of_mem_primeFactors hp))
    intro ok
    by_contra bad
    obtain ⟨p,pp,dv,pz⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact ok p (pp.mem_primeFactors pz zp.ne') dv
  rw [eq]
  exact aly_sift D _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

#print axioms aly_multiple
#print axioms aly_closed
#print axioms aly_omit_closed
#print axioms aly_sift
#print axioms aly_free_mass

end FiveSeedForest
