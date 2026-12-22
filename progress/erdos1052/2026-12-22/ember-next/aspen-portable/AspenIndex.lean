import AspenBase
import AspenRecurrence

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

theorem aspen_index (big : 1<q) (eq : H=q^h*t) (nd : ¬q∣t) :
    ∃j≤h+2, ¬q^(2*j)∣H*alderCatalan j ∧ ∀i<j,q^(2*i)∣H*alderCatalan i := by
  obtain ⟨p,b,v,z,pp,fac,co,unit⟩ := hazel_prime big nd
  obtain ⟨m,lo,hi,good⟩ := aspen_catalan pp ((h+3)/2)
  have miss : ¬q^(2*m)∣H*alderCatalan m := by
    intro dv
    have cut := (pow_dvd_pow q (show h+1≤2*m by omega)).trans dv
    rw [pow_succ,eq,mul_assoc] at cut
    have link := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<q^h) cut
    have bp : 0<b := by by_contra! low;rw [show b=0 by omega,zero_mul] at fac;omega
    rw [fac,co,mul_assoc] at link
    have hit := (dvd_mul_right p v).trans (Nat.dvd_of_mul_dvd_mul_left bp link)
    exact (pp.dvd_mul.mp hit).elim unit good
  have some : ∃i,¬q^(2*i)∣H*alderCatalan i := ⟨m,miss⟩
  refine ⟨Nat.find some,(Nat.find_min' some miss).trans (by omega),Nat.find_spec some,?_⟩
  intro i il
  exact not_not.mp (Nat.find_min some il)

theorem aspen_prefix (prev : ∀i<j,q^(2*i)∣H*alderCatalan i) (B : ℕ) :
    q^(2*j)∣H*(q^2*alderPoly (q^2) B j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have old := ih (fun i hi => prev i (by omega))
    have last := dvd_mul_of_dvd_left (prev j (by omega)) (B^j)
    rw [alder_step,show 2*(j+1)=2*j+2 by omega,pow_add,
      show H*(q^2*(q^2*alderPoly (q^2) B j+alderCatalan j*B^j))=
        (H*(q^2*alderPoly (q^2) B j)+H*alderCatalan j*B^j)*q^2 by ring]
    exact mul_dvd_mul_right (Nat.dvd_add old last) _

theorem aspen_miss (odd : Odd q) (miss : ¬q^(2*j)∣H*alderCatalan j)
    (prev : ∀i<j,q^(2*i)∣H*alderCatalan i) (u : ℕ) :
    ¬q^(2*j+1)∣q*H*alderPoly (q^2) (2^u) (j+1) := by
  intro hit
  have qp : 0<q := by have := Nat.odd_iff.mp odd;omega
  rw [pow_succ',mul_assoc] at hit
  have link := Nat.dvd_of_mul_dvd_mul_left qp hit
  rw [alder_step,mul_add,←mul_assoc H (alderCatalan j)] at link
  have last := (Nat.dvd_add_iff_right (aspen_prefix prev (2^u))).mpr link
  exact miss ((((Nat.coprime_two_right.mpr odd).pow_left (2*j)).pow_right u).pow_right j
    |>.dvd_of_dvd_mul_right last)

#print axioms aspen_index
#print axioms aspen_prefix
#print axioms aspen_miss

end FiveSeedForest
