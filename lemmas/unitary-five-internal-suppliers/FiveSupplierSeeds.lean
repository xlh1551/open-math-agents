import FiveFinalSuppliers

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem periodic {b q T : ℕ} (unit : b^T ≡ 1 [MOD q]) (m : ℕ) :
    q∣b^m+1 ↔ q∣b^(m%T)+1 := by
  have power : b^m ≡ b^(m%T) [MOD q] := calc
    b^m = b^(m%T)*(b^T)^(m/T) := by conv_lhs => rw [←Nat.mod_add_div m T,pow_add,pow_mul]
    _ ≡ b^(m%T)*1^(m/T) [MOD q] := (Nat.ModEq.refl _).mul (unit.pow _)
    _ = _ := by simp
  have add := power.add (Nat.ModEq.refl 1)
  exact ⟨fun hd => Nat.modEq_zero_iff_dvd.mp (add.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)),
    fun hd => Nat.modEq_zero_iff_dvd.mp (add.trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩

private theorem no_even_seed (q b T m : ℕ) (nz : 0<T) (evT : 2∣T)
    (unit : b^T ≡ 1 [MOD q]) (table : ∀ i : Fin T, 2∣i.val → ¬q∣b^i.val+1)
    (ev : 2∣m) : ¬q∣b^m+1 := by
  intro hd
  have md : 2∣m%T := (Nat.dvd_mod_iff evT).mpr ev
  exact table ⟨m%T,Nat.mod_lt _ nz⟩ md ((periodic unit m).mp hd)

private theorem five_no_quinary {p e : ℕ} (pin : p∈({11,23,29,47,59}:Finset ℕ))
    (ev : 2∣e) : ¬p∣5^e+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin
  rcases pin with rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact no_even_seed _ 5 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 46 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
    | exact no_even_seed _ 5 58 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev

private theorem pair29 {m : ℕ} (hd : 29∣2^m+1) : 113∣2^m+1 := by
  have eq := (periodic (by decide +kernel : 2^28 ≡ 1 [MOD 29]) m).mp hd
  have table : ∀ i : Fin 28, 29∣2^i.val+1 → 113∣2^i.val+1 := by decide +kernel
  exact (periodic (by decide +kernel : 2^28 ≡ 1 [MOD 113]) m).mpr (table ⟨m%28,Nat.mod_lt _ (by decide)⟩ eq)

private theorem five_no_binary {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ev : 2∣padicValNat 2 n)
    (pin : p∈({11,23,29,47,59}:Finset ℕ)) (pm : p∈simple n) :
    ¬p∣2^(padicValNat 2 n)+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin
  rcases pin with rfl|rfl|rfl|rfl|rfl
  · exact no_even_seed 11 2 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
  · exact no_even_seed 23 2 22 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
  · intro hd
    obtain ⟨hP,_,E⟩ := setup h hs
    obtain ⟨_,s2,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
    have other := s2 113 (by decide) (by decide) (by decide) (pair29 hd)
    have := s3 3 (by decide) (by decide) (by decide) 29 pm 113 other (by decide) (by decide)
    omega
  · exact no_even_seed 47 2 46 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev
  · exact no_even_seed 59 2 58 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) ev

theorem internal_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∃ p∈({11,23,29,47,59}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      (¬p∣2^(padicValNat 2 n)+1) ∧ (¬p∣5^n.factorization 5+1) ∧
      (∃ y∈simple n, p∣y+1 ∧ y%3=1) ∧ (∀ y∈simple n, 3∣y+1 → y=p) := by
  obtain ⟨p,pin,pm,pe,only⟩ := five_suppliers h hs res big large
  have ev : 2∣padicValNat 2 n := by
    by_contra odd
    have source := odd_binary_source h hs (Nat.odd_iff.mpr (by omega))
    exact no_103_when_five_two_mod_four h hs res (force_103 h hs source big large)
  have nb := five_no_binary h hs ev pin pm
  have nf := five_no_quinary pin (by omega : 2∣n.factorization 5)
  refine ⟨p,pin,pm,pe,nb,nf,?_,only⟩
  obtain ⟨hP,_,E⟩ := setup h hs
  have pp := (hP p pm).1
  have hd := (Finset.dvd_prod_of_mem (fun a : ℕ => a) pm).mul_left (2^(padicValNat 2 n+1)*5^n.factorization 5)
  change p∣2^(padicValNat 2 n+1)*5^n.factorization 5*∏ x∈simple n,x at hd
  unfold simple at hd
  rw [← E] at hd
  rcases pp.dvd_mul.mp hd with seed|last
  · rcases pp.dvd_mul.mp seed with b|f
    · exact (nb b).elim
    · exact (nf (by simpa only [Nat.add_comm 1] using f)).elim
  · obtain ⟨y,ym,yd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp last
    refine ⟨y,ym,yd,?_⟩
    have yp := hP y ym
    have twice := two_mul_le pp (hP p pm).2 yp.1 yp.2 yd
    have pl : 7≤p := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at pin;omega
    have nz : ¬3∣y := fun div => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three yp.1).mp div;omega
    have nedge : ¬3∣y+1 := fun div => by have := only y ym div;omega
    omega

end FiveLeafProduct
