import FiveSparseCertificate

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem mass_for_weight {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (missing : q∉simple n) (W : ℕ → ℚ)
    (bounds : ∀ p, 2≤p → component p≤W p ∧ W p≤envelope p)
    (steps : ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤d) →
      W c≠envelope c → component c*W p≤W c) :
    (2:ℚ)≤(1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,W s)*tailFactor := by
  classical
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨L,sub,leaf,abund⟩ := master_gen hP (hK5 _) (by positivity) E W
    (fun p pm => bounds p (hP p pm).1.two_le)
    steps
  have form (p : ℕ) (mem : p∈L) : ∃ t a : ℕ, 1≤t ∧ p+1=2^t*5^a := by
    obtain ⟨t,a,f⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=5) (Nat.succ_ne_zero p)
      (fun c cp c2 cd => Finset.mem_singleton.mp (leaf p mem c cp c2 cd))
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    refine ⟨t,a,?_,f⟩
    by_contra! zz
    rw [show t=0 by omega,pow_zero,one_mul] at f
    omega
  have small (p : ℕ) (mem : p∈L) (t a : ℕ) (bound : t≤14) (ab : a<6) (eq : p+1=2^t*5^a) :
      p∈smallLeaves.erase q := by
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    have pos : 0<t := by by_contra! zz;rw [Nat.eq_zero_of_le_zero zz,pow_zero,one_mul] at eq;omega
    exact Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ sub mem),leaf_in_table prime.1 pos bound ab eq⟩
  have lb : ∀ p∈smallLeaves.erase q,1≤W p := by
    intro p pm
    have mem := Finset.mem_of_mem_erase pm
    have pos : 2≤p := by
      by_contra! sm
      have : p=0 ∨ p=1 := by omega
      rcases this with rfl|rfl <;> norm_num [smallLeaves] at mem
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))) (show 1+1/(p:ℚ)≤W p from (bounds p pos).1)
  have rect := rectangle (by decide : 3≤2^14) (by decide : 1≤6) L (smallLeaves.erase q) W form small
    (fun p pm => (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (show 1+1/(p:ℚ)≤W p from (bounds p (hP p (sub pm)).1.two_le).1))
    (fun p pm => (bounds p (hP p (sub pm)).1.two_le).2) lb
  have frac : ((1+5^n.factorization 5 : ℕ):ℚ)/((5^n.factorization 5:ℕ):ℚ)=1+1/(5:ℚ)^(n.factorization 5) := by
    push_cast; field_simp; ring
  rw [frac] at abund
  exact abund.trans (by
    simpa only [tailFactor,mul_assoc] using mul_le_mul_of_nonneg_left rect
      (by positivity : (0:ℚ)≤(1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(5:ℚ)^n.factorization 5)))


theorem sparse_mass {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (source : ∀ p∈simple n, 3∣p+1 → 131073≤p)
    (missing : q∉simple n) (rows : List WeightRow) (valid : validRows rows q=true) :
    (2:ℚ)≤(1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,sparseWeight rows s)*tailFactor := by
  exact mass_for_weight h hs missing (sparseWeight rows) (fun _ => sparse_bounds rows)
    (sparse_steps h hs source missing rows valid)

def sparseTest (rows : List WeightRow) (q : ℕ) : ℚ :=
    (1+1/(2:ℚ)^16)*(1+1/(5:ℚ)^16)*(∏ p∈smallLeaves.erase q,sparseWeight rows p)*tailFactor

theorem force_of_rows {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (source : ∀ p∈simple n, 3∣p+1 → 131073≤p)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) (rows : List WeightRow) (valid : validRows rows q=true)
    (cert : sparseTest rows q<2) : q∈simple n := by
  by_contra missing
  have room := sparse_mass h hs source missing rows valid
  have bin : (1:ℚ)+1/2^(padicValNat 2 n) ≤ 1+1/2^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have five : (1:ℚ)+1/5^n.factorization 5 ≤ 1+1/5^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) large)
  have posW : 0≤∏s∈smallLeaves.erase q,sparseWeight rows s := by
    apply Finset.prod_nonneg
    intro s mem
    have sm := Finset.mem_of_mem_erase mem
    have lb : 2≤s := by
      by_contra! z
      have alt : s=0 ∨ s=1 := by omega
      rcases alt with rfl|rfl <;> norm_num [smallLeaves] at sm
    exact (by dsimp [component];positivity : 0≤component s).trans (sparse_bounds rows lb).1
  have tail : 0≤tailFactor := by decide +kernel
  exact (not_le_of_gt cert) (room.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul bin five (by positivity) (by positivity)) posW) tail))

end FiveLeafProduct
