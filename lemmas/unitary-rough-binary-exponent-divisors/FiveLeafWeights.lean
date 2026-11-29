import FiveLeafSource

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- Weights for the branches through 3, 7 and 13. -/
def weight (skip13 : Bool) (q : ℕ) : ℚ :=
  if q=3 then (4/3)*(258/256)
  else if q=7 then if skip13 then (8/7)*(140/138) else (8/7)*(14/13)*(104/102)
  else if q=13 then (14/13)*(104/102)
  else envelope q

private theorem weight_bounds (mode : Bool) {p : ℕ} (pp : 2≤p) :
    1+1/(p:ℚ)≤weight mode p ∧ weight mode p≤envelope p := by
  by_cases a : p=3
  · subst p;norm_num [weight,envelope]
  by_cases b : p=7
  · subst p;cases mode <;> norm_num [weight,envelope]
  by_cases c : p=13
  · subst p;norm_num [weight,envelope]
  simpa [weight,a,b,c,envelope] using And.intro (one_add_le_B pp) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))

private theorem parent13 {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : 13∣p+1) : 103≤p := by
  by_contra! lo
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have small : p=25 ∨ p=51 ∨ p=77 := by omega
  rcases small with rfl|rfl|rfl <;> norm_num at pp

private theorem parent7 {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : 7∣p+1) : p=13 ∨ 41≤p := by
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have small : p=13 ∨ p=27 ∨ 41≤p := by omega
  rcases small with a|rfl|b
  · exact Or.inl a
  · norm_num at pp
  · exact Or.inr b

private theorem well_weighted {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mode : Bool) (abs : mode=true → 13∉simple n) :
    ∀ p ∈ simple n, ∀ c ∈ simple n, c∣p+1 → weight mode c≠envelope c →
      (1+1/(c:ℚ))*weight mode p≤weight mode c := by
  intro p pm c cm dv diff
  obtain ⟨hP,_,E⟩ := setup h hs
  have pp := hP p pm
  have upper := (weight_bounds mode pp.1.two_le).2
  have lower (t : ℕ) (big : 2≤t) (low : t≤p) :
      weight mode p≤((t:ℚ)+1)/((t:ℚ)-1) := upper.trans (B_anti big low)
  by_cases c3 : c=3
  · subst c
    have big := lower 257 (by decide) ((large_parent_of_three h hs four).2 p pm dv)
    apply (mul_le_mul_of_nonneg_left big (by positivity : (0:ℚ)≤1+1/3)).trans
    norm_num [weight]
  by_cases c7 : c=7
  · subst c
    rcases parent7 pp.1 pp.2 dv with rfl|hi
    · have no : mode=false := by cases mode <;> simp_all
      rw [no];norm_num [weight]
    · have high : 139≤p := by
        by_contra! low
        have odd := Nat.odd_iff.mp (pp.1.odd_of_ne_two pp.2)
        have list : p=41 ∨ p=55 ∨ p=69 ∨ p=83 ∨ p=97 ∨ p=111 ∨ p=125 := by omega
        obtain ⟨_,_,_,_,_,s6,_,_⟩ := facts hP (hK5 _) E
        rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have := (large_parent_of_three h hs four).2 41 pm (by decide);omega
        · exact (by norm_num : ¬Nat.Prime 55) pp.1
        · exact (by norm_num : ¬Nat.Prime 69) pp.1
        · have := (large_parent_of_three h hs four).2 83 pm (by decide);omega
        · exact s6 7 (by decide) (by decide) (by decide) 97 pm (by decide)
        · exact (by norm_num : ¬Nat.Prime 111) pp.1
        · exact (by norm_num : ¬Nat.Prime 125) pp.1
      have big := lower 139 (by decide) high
      apply (mul_le_mul_of_nonneg_left big (by positivity : (0:ℚ)≤1+1/7)).trans
      cases mode <;> norm_num [weight]
  by_cases c13 : c=13
  · subst c
    have big := lower 103 (by decide) (parent13 pp.1 pp.2 dv)
    apply (mul_le_mul_of_nonneg_left big (by positivity : (0:ℚ)≤1+1/13)).trans
    norm_num [weight]
  exact (diff (by simp [weight,c3,c7,c13])).elim

def tailFactor : ℚ := ((2:ℚ)^14/((2:ℚ)^14-2))^6 * ((5:ℚ)^6/((5:ℚ)^6-3))

/-- The right hand side uses only a finite list of smooth primes and
the explicit geometric tail. One missing prime may be discarded. -/
theorem leaf_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n)
    (mode : Bool) (abs : mode=true → 13∉simple n) (q : ℕ) (missing : q∉simple n) :
    (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,weight mode s)*tailFactor := by
  classical
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨L,sub,leaf,abund⟩ := master_gen hP (hK5 _) (by positivity) E (weight mode)
    (fun p pm => weight_bounds mode (hP p pm).1.two_le)
    (fun p pm c cm dv _ diff => well_weighted h hs four mode abs p pm c cm dv diff)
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
  have lb : ∀ p∈smallLeaves.erase q,1≤weight mode p := by
    intro p pm
    have mem := Finset.mem_of_mem_erase pm
    have pos : 2≤p := by
      by_contra! sm
      have : p=0 ∨ p=1 := by omega
      rcases this with rfl|rfl <;> norm_num [smallLeaves] at mem
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))) (weight_bounds mode pos).1
  have rect := rectangle (by decide : 3≤2^14) (by decide : 1≤6) L (smallLeaves.erase q) (weight mode) form small
    (fun p pm => (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (weight_bounds mode (hP p (sub pm)).1.two_le).1)
    (fun p pm => (weight_bounds mode (hP p (sub pm)).1.two_le).2) lb
  have frac : ((1+5^n.factorization 5 : ℕ):ℚ)/((5^n.factorization 5:ℕ):ℚ)=1+1/(5:ℚ)^(n.factorization 5) := by
    push_cast; field_simp; ring
  rw [frac] at abund
  exact abund.trans (by
    simpa only [tailFactor,mul_assoc] using mul_le_mul_of_nonneg_left rect
      (by positivity : (0:ℚ)≤(1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(5:ℚ)^n.factorization 5)))

end FiveLeafProduct
