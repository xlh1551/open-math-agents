import MahoniaSign
import MahoniaLevel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem mhn_budget (fac : e=p^2) (rk : R≤2*K+32)
    (le : elmDistance e (2*j)≤22+2*K) (good : p%2^R∉range (2^(K+17))) :
    elmDistance e (2*j)+12≤Nat.log 2 e ∧ R≤j := by
  have big : 2^(K+17)≤p :=
    (le_of_not_gt (mt mem_range.mpr good)).trans (Nat.mod_le _ _)
  have low : 2^(2*K+34)≤e := by
    rw [fac,show 2*K+34=(K+17)*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left big 2
  have lg := Nat.le_log_of_pow_le (by decide : 1<2) low
  have exp := Nat.lt_two_pow_self (n:=2*K+32)
  rw [show 2*K+34=2*K+32+2 by omega,pow_add (2:ℕ) (2*K+32) 2] at low
  unfold elmDistance at le ⊢
  omega

theorem mhn_row_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (eq : elmDistance (padicValNat 2 n) (2*bayWidth d)=23+2*i)
    (posR : 1≤R) (rj : R≤bayWidth d)
    (budget : elmDistance (padicValNat 2 n) (2*bayWidth d)+12≤Nat.log 2 (padicValNat 2 n)) :
    let u := elmDistance (padicValNat 2 n) (2*bayWidth d)
    p%2^R∈mhnRow R u (i+2) ((d-1)%2^R) := by
  intro u
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left bad.not_ge
  have dd := (Nat.mod_modEq (d-1) (2^R)).add_right 1
  rw [Nat.sub_add_cancel dp.one_le] at dd
  have res : padicValNat 2 n%6=1 := D.residue
  have op := pp.odd_of_ne_two (by intro e;rw [e] at fac;omega)
  have rp := Nat.mod_modEq p (2^R)
  have odd : Odd (p%2^R) := by
    apply Nat.odd_iff.mpr
    exact (show p%2^R%2=p%2 from rp.of_dvd (pow_dvd_pow 2 posR)).trans (Nat.odd_iff.mp op)
  have lt : p%2^R∈range (2^R) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  unfold mhnRow
  rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with upper|lower
  · obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
    have lo : 27≤elmDistance (padicValNat 2 n) (2*bayWidth d) := by
      have := ist_square_failure D free pp fac bad
      unfold elmDistance
      omega
    obtain ⟨c,pos,cap,hit⟩ := mhn_upper H pp op fac dv lo (hls_distance D free bad upper) bad rj dd rp
    exact mem_union_right _ (mem_union_right _
      (mem_filter.mpr ⟨lt,odd,c,pos,lmn_cap eq cap,hit⟩))
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨v,m,q,H⟩ := ist_record fail lower
  have sp := H.lower.split
  have same : v=elmDistance (padicValNat 2 n) (2*bayWidth d) := by unfold elmDistance;omega
  rw [same] at H
  obtain ⟨c,pos,cap,hit⟩ := mhn_lower fail pp fac H budget rj dd rp
  rcases hit with poshit|neghit
  · exact mem_union_left _ (mem_filter.mpr ⟨lt,odd,c,pos,lmn_cap eq cap,poshit⟩)
  exact mem_union_right _ (mem_union_left _
    (mem_filter.mpr ⟨lt,odd,c,pos,lmn_cap eq cap,neghit⟩))

theorem mhn_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (kr : K+1≤R) (rk : R≤2*K+32)
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤22+2*K)
    (good : p%2^R∉range (2^(K+17))) :
    ∃ i : ℕ, i<K ∧ p%2^R∈mhnLevel R i := by
  obtain ⟨_,_,_,_,eight,_,odd,_⟩ := dill_data D free bad
  have lo : 23≤elmDistance (padicValNat 2 n) (2*bayWidth d) := by
    have := ist_square_failure D free pp fac bad
    unfold elmDistance
    omega
  obtain ⟨i,eq⟩ : ∃ i : ℕ, elmDistance (padicValNat 2 n) (2*bayWidth d)=23+2*i :=
    ⟨(elmDistance (padicValNat 2 n) (2*bayWidth d)-23)/2,by omega⟩
  have posR : 1≤R := by omega
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have word := mhnPrior_quill_all_mem (mhnPrior_quinoa_path fail) R
  have parity : Odd ((d-1)%2^R+1) := by
    have hit : (d-1)%2^R%2=(d-1)%2 := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 posR)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨budget,rj⟩ := mhn_budget fac rk le good
  have row := mhn_row_failure D free pp fac bad eq posR rj budget
  rw [eq] at row
  refine ⟨i,by omega,?_⟩
  unfold mhnLevel
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨word,parity⟩,row⟩

#print axioms mhn_budget
#print axioms mhn_row_failure
#print axioms mhn_failure

end FiveSeedForest
