import Ternary764ComponentSource
import Ternary764Tuples
open Finset
namespace Ternary764
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- Discard primes in S which are irrelevant to either seed. -/
theorem exact_component {B k : ℕ} {S : Finset ℕ} (Bp : 0<B) (H : Completion B k S) :
    ∃ T⊆S, ∃ h v : ℕ, v≤764 ∧
      B*(3^764+1)*(∏q∈T,(q+1))=2^h*3^v*(∏q∈T,q) := by
  classical
  let D := B*(3^764+1)
  have dp : 0<D := Nat.mul_pos Bp (Nat.succ_pos (3^764))
  have root {r : ℕ} (rp : r.Prime) (rb : 3<r) (rd : r∣D) : r∈S := member H rp rb (rd.trans (dvd_mul_right ..))
  have separated {q r : ℕ} (qm : q∈S) (qd : q∣D) (rm : r∈S) (e : q∣r+1) : False :=
    no_square H (H.primes q qm).1 (H.primes q qm).2 (Nat.mul_dvd_mul qd (e.trans (Finset.dvd_prod_of_mem (fun a : ℕ => a+1) rm)))
  obtain ⟨T,sub,roots,edges,_,incoming⟩ := X2ForestSource.component_set (D:=1) (P:=S) (C:=D) (dvd_refl D)
    (fun q qm _ um _ vm => child_unique H um vm (H.primes q qm).1 (H.primes q qm).2)
    (fun _ qm qd _ rm => separated qm qd rm)
    (fun q qm q1 => False.elim ((H.primes q qm).1.not_dvd_one q1))
    (fun q qm q1 => False.elim ((H.primes q qm).1.not_dvd_one q1))
  let Z := D*∏q∈T,(q+1)
  have zp : 0<Z := Nat.mul_pos dp (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  have zdiv : Z∣D*∏q∈S,(q+1) := Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have rt {r : ℕ} (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) : 3<r := by have := rp.two_le;omega
  have support := fun q qp q2 q3 => X2ForestSource.component_primes (dvd_refl D) sub
    (fun _ pp p2 p3 => root pp (rt pp p2 p3))
    (fun _ pp p2 p3 _ rm => child_member H rm pp (rt pp p2 p3))
    roots edges incoming (q:=q) qp q2 q3
  have sd41 : 41∣D := (show 41∣3^764+1 by decide +kernel).trans (dvd_mul_left ..)
  have tm : 41∈T := (roots 41 (root (by norm_num) (by decide) sd41) sd41).mpr sd41
  have d3 : 3∣Z := ((by decide : 3∣41+1).trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) tm)).trans (dvd_mul_left ..)
  have d2 : 2∣Z := (((by decide +kernel : 2∣3^764+1).trans (dvd_mul_left ..)).trans (dvd_mul_right ..))
  have eq := X2ForestSource.component_factorization zp.ne' d2 d3
    (T:=T) (fun q qm => ⟨(H.primes q (sub qm)).1,by have := (H.primes q (sub qm)).2;omega,by have := (H.primes q (sub qm)).2;omega⟩)
    support (fun q qm d => no_square H (H.primes q (sub qm)).1 (H.primes q (sub qm)).2 ((pow_two q ▸ d).trans zdiv))
    (Nat.prod_primeFactors_pow_factorization zp.ne').symm
  have cop : (3:ℕ).Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr fun q qm =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun d => (show q≠3 by have := (H.primes q qm).2;omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (H.primes q qm).1).mp d).symm)
  have into := (Nat.ordProj_dvd Z 3).trans (zdiv.trans H.divides)
  have remove := (cop.pow_left (Z.factorization 3)).dvd_of_dvd_mul_right into
  have final := ((show Nat.Coprime 3 2 by decide).pow_left (Z.factorization 3) |>.pow_right k).dvd_of_dvd_mul_left remove
  exact ⟨T,sub,_,_,(Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp final,eq⟩

theorem normalize_component {a h v : ℕ} {T : Finset ℕ} (pos : ∀q∈T,0<q) (cap : v≤764)
    (eq : (2^a+1)*(3^764+1)*(∏q∈T,(q+1))=2^h*3^v*(∏q∈T,q)) :
    (3^764+1 : ℚ)*ratio (2^a)*(∏q∈T,ratio q)=2^(h-a)*3^v := by
  have le : a≤h := by
    by_contra! fail
    have left := Nat.pow_lt_pow_right (by decide : 1<2) fail
    have vv := Nat.pow_le_pow_right (by decide : 0<3) cap
    have pr := Finset.prod_le_prod' (s:=T) (fun (q:ℕ) (_ : q∈T) => Nat.le_succ q)
    have pp := Finset.prod_pos pos
    have small := Nat.mul_lt_mul_of_lt_of_le (show 2^h<2^a+1 by omega) (show 3^v≤3^764+1 by omega) (Nat.succ_pos (3^764))
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_lt_of_le small pr (Finset.prod_pos (fun q (_ : q∈T) => Nat.succ_pos q)))) eq.symm
  have rat : ∀ q∈T, ratio q * (q:ℚ)=(q:ℚ)+1 := by
    intro q qm
    have nz : (q:ℚ)≠0 := by exact_mod_cast (pos q qm).ne'
    unfold ratio;field_simp
  have prod : (∏q∈T,ratio q)*(∏q∈T,(q:ℚ))=∏q∈T,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib];exact Finset.prod_congr rfl rat
  have neq : (2:ℚ)^a*(∏q∈T,(q:ℚ))≠0 := by
    apply mul_ne_zero (by positivity)
    exact Finset.prod_ne_zero_iff.mpr (fun q qm => by exact_mod_cast (pos q qm).ne')
  apply mul_right_cancel₀ neq
  have norm : ratio (2^a)*(2:ℚ)^a=(2:ℚ)^a+1 := by unfold ratio;push_cast;field_simp
  have ex : (2:ℚ)^(h-a)*(2:ℚ)^a=2^h := by rw [←pow_add,Nat.sub_add_cancel le]
  calc
    _ = (ratio (2^a)*(2:ℚ)^a)*(3^764+1)*((∏q∈T,ratio q)*(∏q∈T,(q:ℚ))) := by ring
    _ = (2:ℚ)^h*3^v*(∏q∈T,(q:ℚ)) := by
      rw [norm,prod]
      have cast := congrArg (fun z : ℕ => (z:ℚ)) eq
      push_cast at cast
      exact cast
    _ = _ := by rw [←ex];ring
end Ternary764
