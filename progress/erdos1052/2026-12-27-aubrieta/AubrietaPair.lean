import AubrietaWindow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

theorem aub_pair {z : ℕ} (zm : z∈S) (pos : 0<charge T z) (cost : oddCost S T=2) :
    ∃ w∈S,aubOdd S T=z*w := by
  have total : (∑s∈S.erase z,charge T s)+charge T z=2 :=
    (sum_erase_add _ _ zm).trans cost
  unfold aubOdd
  rw [←mul_prod_erase S (fun s => s^charge T s) zm]
  by_cases h : charge T z=2
  · refine ⟨z,zm,?_⟩
    have zero : ∀ s∈S.erase z,charge T s=0 := by
      intro s sm
      have := single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) sm
      omega
    rw [prod_eq_one (fun s sm => by rw [zero s sm,pow_zero]),mul_one,h,sq]
  have one : (∑s∈S.erase z,charge T s)=1 := by omega
  obtain ⟨w,wm,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑s∈S.erase z,charge T s)≠0 by omega)
  have rest := (sum_erase_add _ _ wm).trans one
  refine ⟨w,mem_of_mem_erase wm,?_⟩
  rw [show charge T z=1 by omega,pow_one,prod_eq_single_of_mem w wm,show charge T w=1 by omega,pow_one]
  intro s sm ne
  have := single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,sm⟩)
  rw [show charge T s=0 by omega,pow_zero]

theorem aub_root {r : ℕ} (m : T∈ascCandidates S p) (rm : r∈T)
    (rd : r∣arnU p) (mod : r%8=3) : 6*p<r := by
  obtain ⟨lo,_,res,_⟩ := aub_spec m rm
  have pr := (asc_mem.mp m).2.2.2.2.1
  obtain ⟨k,hk⟩ := ast_order m rm rd
  have kop : k%6=0 := by
    have eq := congrArg (fun x : ℕ => x%6) hk
    change (r-1)%6=p*k%6 at eq
    rw [Nat.mul_mod,pr,one_mul,Nat.mod_mod] at eq
    omega
  have kne : k≠0 := by intro h;rw [h,mul_zero] at hk;omega
  have := Nat.mul_le_mul_right p (show 6≤k by omega)
  rw [mul_comm k p] at this
  omega

def AubResidual (S D : Finset ℕ) (w b : ℕ) : Prop :=
  oddCost S D≤1 ∧ shiftProduct D∣2^(b*D.card)*(w*(∏ q∈D,q))

theorem aub_cancel {z w r : ℕ} (m : T∈ascCandidates S p) (eq : aubOdd S T=z*w)
    (rm : r∈T) (out : r∉aubSmall T b) (dv : z∣r+1) :
    let D := aubSmall T b
    shiftProduct D∣2^(b*D.card)*(w*(∏ q∈D,q)) := by
  intro D
  have sub : D⊆T := aub_small T b
  have hit : z*shiftProduct D∣arnU p*shiftProduct T := by
    apply dvd_mul_of_dvd_right
    change z*shiftProduct D∣∏ q∈T,(q+1)
    rw [←prod_sdiff sub]
    exact mul_dvd_mul (dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1)
      (mem_sdiff.mpr ⟨rm,out⟩))) dvd_rfl
  rw [asc_balance m,aub_split_pay m,eq,←prod_sdiff sub] at hit
  have clear : shiftProduct D∣(2^charge T 2*(w*(∏ q∈D,q)))*(∏ q∈T \ D,q) := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos dv (Nat.succ_pos _))
    convert hit using 1
    ring
  exact aub_shorten ((aub_coprime m b).dvd_of_dvd_mul_right clear)

theorem aub_paid (m : T∈ascCandidates S p) (cost : oddCost S T=2) :
    ∃ z∈S,z%3=2 ∧ ∃ w∈S,aubOdd S T=z*w ∧
      ∀ b : ℕ,2^b≤6*p → AubResidual S (aubSmall T b) w b := by
  obtain ⟨_,shape,_,_,_,_,_,_,_,_,_,r,rm,rd,mod,z,zm,res,dv⟩ := asc_mem.mp m
  have zp := asc_base shape (mem_insert_of_mem (b:=2) zm)
  have pos : 0<charge T z := zp.factorization_pos_of_dvd
    (show shiftProduct T≠0 from (prod_pos (fun q (_ : q∈T) => Nat.succ_pos q)).ne')
    (dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm))
  obtain ⟨w,wm,eq⟩ := aub_pair zm pos cost
  refine ⟨z,zm,res,w,wm,eq,?_⟩
  intro b small
  let D := aubSmall T b
  have out : r∉D := fun h => (aub_root m rm rd mod).not_ge ((mem_filter.mp h).2.le.trans small)
  have pay : 0<oddCost S {r} := by
    apply lt_of_lt_of_le _ (single_le_sum (f:=charge {r}) (fun _ _ => Nat.zero_le _) zm)
    rw [singleton_charge]
    exact zp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have sub : insert r D⊆T := insert_subset rm (filter_subset _ _)
  have h := (arn_cost_mono S sub).trans cost.le
  rw [cost_by_vertex,sum_insert out,←cost_by_vertex] at h
  refine ⟨?_,aub_cancel m eq rm out dv⟩
  change oddCost S D≤1
  omega

#print axioms aub_pair
#print axioms aub_root
#print axioms aub_cancel
#print axioms aub_paid

end FiveSeedForest
