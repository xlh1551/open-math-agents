import FivePrice361Suppliers
import FiveBinaryPoolRule

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 2500000

private theorem no_binary_root_15493 {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ¬15493∣2^(padicValNat 2 n)+1 := by
  intro hit
  have residue := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have div := index_order odd hit
  have endpoint : (-2:ZMod 15493)^15492=1 :=
    (FiveBinaryPool.fast_iff (by decide) (by decide)).mp (by decide +kernel)
  have midpoint : (-2:ZMod 15493)^7746≠1 := by
    intro h
    have fast := (FiveBinaryPool.fast_iff (by decide) (by decide)).mpr h
    exact (by decide +kernel : FermatIndexClosure.power (15493-2) 30 7746 15493≠1) fast
  have cop := ((Nat.coprime_two_left.mpr odd).of_dvd_right div).symm
  have dv : orderOf (-2:ZMod 15493)∣7746*2 := orderOf_dvd_of_pow_eq_one endpoint
  exact midpoint (orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_mul_right.mp dv))

private theorem not_small_parent {r k u : ℕ} (kl : k<20) (price : u∣361)
    (value : r+1=2^k*u*15493) (rlo : 6022≤r) (rhi : r<588733)
    (rres : r%6=1) : ¬r.Prime := by
  have ud : u∈({1,19,361}:Finset ℕ) := by
    have tab : ∀x∈(361:ℕ).divisors,x∈({1,19,361}:Finset ℕ) := by decide +kernel
    exact tab u (Nat.mem_divisors.mpr ⟨price,by decide⟩)
  have tab :
      ∀i : Fin 20, ∀p∈({1,19,361}:Finset ℕ),
      let m:=2^i.val*p*15493-1
      6022≤m → m<588733 → m%6=1 → m=30985 ∨ m=123943 ∨ m=495775 := by decide +kernel
  have eq : 2^k*u*15493-1=r := by omega
  have result : 6022≤r → r<588733 → r%6=1 → r=30985 ∨ r=123943 ∨ r=495775 := by
    simpa only [eq] using tab ⟨k,kl⟩ u ud
  rcases result rlo rhi rres with rfl|rfl|rfl
  · intro pr
    rcases (Nat.dvd_prime pr).mp (by decide : 5∣30985) with h|h <;> omega
  · intro pr
    rcases (Nat.dvd_prime pr).mp (by decide : 41∣123943) with h|h <;> omega
  · intro pr
    rcases (Nat.dvd_prime pr).mp (by decide : 5∣495775) with h|h <;> omega

private theorem residue_six (r : ℕ) (h0 : r%3≠0) (h2 : r%3≠2) (hodd : r%2=1) :
    r%6=1 := by omega

private theorem rem31_of_dvd {r : ℕ} (dvd : 31∣r+1) : r%31=30 := by omega

private theorem large_child_impossible {r q : ℕ} (hi : r<588733) (qlo : 6022≤q)
    (size : q*15493≤r+1) : False := by
  have mult := Nat.mul_le_mul_right 15493 qlo
  omega

private theorem bounded_power {r k : ℕ} (hi : r<588733) (pow : 2^k≤r+1) : k<20 := by
  by_contra! bad
  have := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad).trans pow
  omega

/-- When 15493 is used to supply both 61 and 127, its own ordinary
supplier must be at least 588733. -/
theorem price361_parent_of_15493 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (p2 : d≠2) (other : d≠7)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) (has15493 : 15493∈blockForest n S d) :
    ∃r∈blockForest n S d, 15493∣r+1 ∧ 588733≤r := by
  classical
  let T:=blockForest n S d
  have raw : ¬15493∣block d := fun h => no_binary_root_15493 D
    (h.trans ((block_dvd pr.pos).trans (binary_lift D ids)))
  obtain ⟨r,rm,edge⟩ := (seed_or_parent has15493).resolve_left raw
  have supplies := edge.2.2
  refine ⟨r,rm,supplies,?_⟩
  by_contra! hi
  have has61 := (binary_owns_31_pair D big h13 ids pr.pos has31).1
  have has127 := price361_requires_127 D big h13 ids pr other cheap price has31
  have ro : r∈ordinary n S := (mem_filter.mp rm).1
  obtain ⟨rn,r2,rs⟩:=mem_filter.mp ro
  have rp:=Nat.prime_of_mem_primeFactors rn
  have res3:=D.simpleResidue r rn r2 (simple D rp r2 (Nat.dvd_of_mem_primeFactors rn) rs)
  have ne31 : r≠31 := by rintro rfl; norm_num at supplies
  have ne61 : r≠61 := by rintro rfl; norm_num at supplies
  have ne127 : r≠127 := by rintro rfl; norm_num at supplies
  have ne15493 : r≠15493 := by rintro rfl; norm_num at supplies
  have rlo := prime_price361_extra_vertex_ge D ids pr p2 price has31 has61 has127 rm ne31 ne61 ne127
  have r3 : r≠3 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3<6022) rlo)
  have mod3 : r%3≠0 := fun h => r3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have rres : r%6=1 := residue_six r mod3 res3 odd
  let C:=ordinaryChildren n S r
  have sole : C={15493} := by
    ext q
    rw [mem_singleton]
    constructor
    · intro qm
      by_contra nq
      have qo : q∈ordinary n S := (mem_filter.mp qm).1
      have qpr := Nat.prime_of_mem_primeFactors (mem_filter.mp qo).1
      have qdvd := (mem_filter.mp qm).2
      have qt : q∈T := child_in_forest rm qm
      have link : SingleVertexTable.links r q=true := (links_iff _ _).mpr qdvd
      have not31 : q≠31 := by
        intro e
        subst q
        have own := known_supplier_rule D big h13 ro
        have clause := List.all_eq_true.mp own (31,61) (by decide)
        have rem : r%31=30 := rem31_of_dvd qdvd
        simp [rem,ne61] at clause
      have not61 : q≠61 := by
        intro e
        subst q
        exact ne15493 (pool_unique D has15493 rm qpr (by decide) (by decide) link (by decide))
      have not127 : q≠127 := by
        intro e
        subst q
        exact ne15493 (pool_unique D has15493 rm qpr (by decide) (by decide) link (by decide))
      have qlo := prime_price361_extra_vertex_ge D ids pr p2 price has31 has61 has127 qt not31 not61 not127
      have p15493 := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp has15493).1).1
      have both := ((Nat.coprime_primes qpr p15493).mpr nq).mul_dvd_of_dvd_of_dvd qdvd supplies
      have lower := Nat.le_of_dvd (Nat.succ_pos r) both
      exact large_child_impossible hi qlo lower
    · rintro rfl
      exact mem_filter.mpr ⟨(mem_filter.mp has15493).1,supplies⟩
  have eq := vertex_factor D ro
  change r+1=2^((r+1).factorization 2)*oddPrice S {r}*(∏q∈C,q) at eq
  rw [sole,prod_singleton] at eq
  have k : (r+1).factorization 2<20 :=
    bounded_power hi (Nat.le_of_dvd (Nat.succ_pos r) (Nat.ordProj_dvd (r+1) 2))
  exact not_small_parent k (price ▸ local_price_dvd rm) eq rlo hi rres rp

end FiveSeedForest

#print axioms FiveSeedForest.price361_parent_of_15493
