import FivePrice361Parent15493

namespace FiveSeedForest
open FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 2300000

private theorem odd_exponent_excludes_half {q t a : ℕ} (odd : Odd a) (hit : q∣2^a+1)
    (whole : (-2:ZMod q)^(2*t)=1) (half : (-2:ZMod q)^t≠1) : False := by
  have div := index_order odd hit
  have cop := ((Nat.coprime_two_left.mpr odd).of_dvd_right div).symm
  have orderDiv : orderOf (-2:ZMod q)∣t*2 :=
    orderOf_dvd_of_pow_eq_one (by simpa only [Nat.mul_comm] using whole)
  exact half (orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_mul_right.mp orderDiv))

private theorem half_check (q t : ℕ) (lo : 2<q) (halfBound : t<2^30) (wholeBound : 2*t<2^30)
    (one : FermatIndexClosure.power (q-2) 30 (2*t) q=1)
    (other : FermatIndexClosure.power (q-2) 30 t q≠1)
    {a : ℕ} (odd : Odd a) (hit : q∣2^a+1) : False :=
  odd_exponent_excludes_half odd hit
    ((FiveBinaryPool.fast_iff lo wholeBound).mp one)
    (fun h => other ((FiveBinaryPool.fast_iff lo halfBound).mpr h))

/-- All four small supplier candidates have even order for the base −2. -/
theorem price361_small_suppliers_nonroot {q a : ℕ} (odd : Odd a)
    (choice : q∈({15493,31231,37087,44041}:Finset ℕ)) : ¬q∣2^a+1 := by
  simp only [mem_insert,mem_singleton] at choice
  intro hit
  rcases choice with rfl|rfl|rfl|rfl
  · exact half_check 15493 7746 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) odd hit
  · exact half_check 31231 15615 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) odd hit
  · exact half_check 37087 18543 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) odd hit
  · exact half_check 44041 3670 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) odd hit

/-- A small supplier present in a binary component needs another ordinary
prime in the same component to supply it. -/
theorem binary_has_parent_of_small_supplier {n d q : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (dp : 0<d) (hit : q∈blockForest n S d)
    (choice : q∈({15493,31231,37087,44041}:Finset ℕ)) :
    ∃r∈blockForest n S d,q∣r+1 := by
  have residue := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have noRoot : ¬q∣block d := fun h => price361_small_suppliers_nonroot odd choice
    (h.trans ((block_dvd dp).trans (binary_lift D ids)))
  obtain ⟨r,rm,edge⟩ := (seed_or_parent hit).resolve_left noRoot
  exact ⟨r,rm,edge.2.2⟩

private theorem parent_factor_residue {r q k : ℕ} (rres : r%6=1) (qres : q%6=1)
    (eq : r+1=q*k) : k%6=2 := by
  have mulRes := congrArg (·%6) eq
  rw [Nat.mul_mod,qres,one_mul,Nat.mod_mod] at mulRes
  omega

private theorem composite_from_dvd {r p : ℕ} (lo : 1<p) (hi : p<r) (dv : p∣r) :
    ¬r.Prime := by
  intro pr
  rcases (Nat.dvd_prime pr).mp dv with eq|eq <;> omega

/-- The first possible ordinary prime suppliers for the three alternatives
to 15493. Each divisor in the finite exclusions is verified in the kernel. -/
theorem small_supplier_parent_ge {q r : ℕ} (rp : r.Prime) (res : r%6=1)
    (supplies : q∣r+1) :
    (q=31231 → 2123707≤r) ∧ (q=37087 → 519217≤r) ∧ (q=44041 → 352327≤r) := by
  obtain ⟨k,eq⟩ := supplies
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    by_contra! hi
    have kres := parent_factor_residue res (by decide : 31231%6=1) eq
    have short : k<68:=by omega
    have table : ∀j : Fin 68, j.val%6=2 →
        31231*j.val-1 ∈ ({62461,249847,437233,624619,812005,999391,1186777,
          1374163,1561549,1748935,1936321}:Finset ℕ) := by decide +kernel
    have listed := table ⟨k,short⟩ kres
    have form : 31231*k-1=r := by omega
    change 31231*k-1 ∈ _ at listed
    rw [form] at listed
    simp only [mem_insert,mem_singleton] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact composite_from_dvd (p:=7) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=13) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=29) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=31) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=5) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=97) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=23) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=7) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=11) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=5) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=37) (by decide) (by decide) (by decide) rp
  · rintro rfl
    by_contra! hi
    have kres := parent_factor_residue res (by decide : 37087%6=1) eq
    have cases : r=74173 ∨ r=296695 := by omega
    rcases cases with rfl|rfl
    · exact composite_from_dvd (p:=11) (by decide) (by decide) (by decide) rp
    · exact composite_from_dvd (p:=5) (by decide) (by decide) (by decide) rp
  · rintro rfl
    by_contra! hi
    have kres := parent_factor_residue res (by decide : 44041%6=1) eq
    have caseR : r=88081 := by omega
    subst r
    exact composite_from_dvd (p:=7) (by decide) (by decide) (by decide) rp

/-- The price-361 case cannot be confined to ordinary primes below 131072. -/
theorem price361_contains_large_ordinary_prime {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (p2 : d≠2) (other : d≠7)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) :
    ∃r∈blockForest n S d, 131072≤r := by
  have has127 := price361_requires_127 D big h13 ids pr other cheap price has31
  obtain ⟨r,rm,edge⟩ := binary_has_parent_of_127 D ids pr.pos has127
  by_cases hi : 131072≤r
  · exact ⟨r,rm,hi⟩
  have choices := price361_small_supplier D big h13 ids pr p2 other cheap price has31 rm
    (q:=127) (Or.inr rfl) edge (Nat.lt_of_not_ge hi)
  rcases choices with eq|⟨clash,_⟩
  · obtain ⟨s,sm,_,bound⟩ := price361_parent_of_15493 D big h13 ids pr p2 other cheap price has31 (eq ▸ rm)
    exact ⟨s,sm,(by decide : 131072≤588733).trans bound⟩
  · exact False.elim ((by decide : (127:ℕ)≠61) clash)

end FiveSeedForest

#print axioms FiveSeedForest.price361_small_suppliers_nonroot
#print axioms FiveSeedForest.binary_has_parent_of_small_supplier
#print axioms FiveSeedForest.small_supplier_parent_ge
#print axioms FiveSeedForest.price361_contains_large_ordinary_prime
