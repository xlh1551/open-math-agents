import AsclepiasComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p r z : ℕ} {S T : Finset ℕ}

theorem ast_index (m : T∈ascCandidates S p) : 31≤p := by
  obtain ⟨_,_,pp,low,res,_,comp,_⟩ := asc_mem.mp m
  by_contra! h
  rcases (show p=13 ∨ p=19 ∨ p=25 by omega) with e|e|e
  · rw [e] at comp
    exact comp (show Nat.Prime 2731 by norm_num)
  · rw [e] at comp
    exact comp (show Nat.Prime 174763 by norm_num)
  rw [e] at pp
  exact (by decide : ¬Nat.Prime 25) pp

theorem ast_order (m : T∈ascCandidates S p) (rm : r∈T) (dv : r∣arnU p) :
    p∣r-1 := by
  obtain ⟨sub,_,pp,_,res,_⟩ := asc_mem.mp m
  obtain ⟨⟨lo,_⟩,rp,_⟩ := asc_pool.mp (sub rm)
  let : Fact r.Prime := ⟨rp⟩
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have ord := (aph_order pp odd rp (by omega) (dv.trans (arn_factor odd))).1
  have nz : (-2:ZMod r)≠0 := by
    intro h
    have zero : ((2:ℕ):ZMod r)=0 := by push_cast;linear_combination -h
    have := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have := Nat.le_of_dvd (by decide : 0<2) this
    omega
  exact ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem ast_53 (m : T∈ascCandidates S p) (rm : r∈T) (dv : r∣arnU p)
    (mod : r%8=3) (hit : 53∣r+1) : 4027≤r := by
  obtain ⟨sub,_,pp,_⟩ := asc_mem.mp m
  obtain ⟨_,rp,res,_⟩ := asc_pool.mp (sub rm)
  have low := ast_index m
  have pd := ast_order m rm dv
  by_contra! small
  have cases : r=211 ∨ r=1483 ∨ r=2755 := by
    obtain ⟨k,hk⟩ := hit
    have table : (List.range 76).all (fun i => decide
        ((53*i-1)%8=3 → (53*i-1)%3=1 → 53*i-1=211 ∨ 53*i-1=1483 ∨ 53*i-1=2755))=true := by
      decide +kernel
    have row := of_decide_eq_true (List.all_eq_true.mp table k (List.mem_range.mpr (by omega)))
    rw [show 53*k-1=r by omega] at row
    exact row mod res
  rcases cases with h|h|h
  · rw [h] at pd
    change p∣2*3*5*7 at pd
    simp only [pp.dvd_mul] at pd
    rcases pd with ((a|a)|a)|a <;> have := Nat.le_of_dvd (by decide) a <;> omega
  · rw [h] at pd
    change p∣2*3*13*19 at pd
    simp only [pp.dvd_mul] at pd
    rcases pd with ((a|a)|a)|a <;> have := Nat.le_of_dvd (by decide) a <;> omega
  rw [h] at rp
  exact (by decide : ¬Nat.Prime 2755) rp

theorem ast_pay (m : T∈ascCandidates S p) (cheap : oddCost S T=1)
    (rm : r∈T) (zm : z∈S) (dv : z∣r+1) :
    ascPay S T=2^(charge T 2)*z := by
  have shape := (asc_mem.mp m).2.1
  have zp := asc_base shape (mem_insert_of_mem (b:=2) zm)
  have no2 : 2∉S := by rcases shape with h|h <;> rw [h] <;> decide
  have pos : 0<charge T z :=
    zp.factorization_pos_of_dvd (show shiftProduct T≠0 from
      (prod_pos (fun q (_ : q∈T) => Nat.succ_pos q)).ne')
      (dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm))
  have total : (∑s∈S.erase z,charge T s)+charge T z=1 :=
    (sum_erase_add _ _ zm).trans cheap
  unfold ascPay
  rw [prod_insert no2,prod_eq_single_of_mem z zm,show charge T z=1 by omega,pow_one]
  intro s sm ne
  have upper : charge T s≤∑u∈S.erase z,charge T u :=
    single_le_sum (f:=charge T) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,sm⟩)
  rw [show charge T s=0 by omega,pow_zero]

theorem ast_price (m : T∈ascCandidates S p) (cheap : oddCost S T=1) :
    ∃ r∈T,r∣arnU p ∧ ∃ z∈S,z%3=2 ∧ z∣r+1 ∧ 31≤p ∧ 61≤r ∧
      (z=53 → 4027≤r) ∧ ascPay S T=2^(charge T 2)*z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,high,r,rm,rd,mod,z,zm,zres,dv⟩ := asc_mem.mp m
  have lo := ast_index m
  have hi := high r rm rd
  exact ⟨r,rm,rd,z,zm,zres,dv,lo,by omega,fun e => ast_53 m rm rd mod (e ▸ dv),
    ast_pay m cheap rm zm dv⟩

#print axioms ast_index
#print axioms ast_order
#print axioms ast_53
#print axioms ast_pay
#print axioms ast_price

end FiveSeedForest
