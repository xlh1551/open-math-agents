import FiveSparseResidues

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- With thirteen already supplied by the five-seed, the chain above seven has exactly two terms. -/
def seedWeight (rows : List WeightRow) (T : ℚ) (a K p : ℕ) : ℚ :=
  if p=3 then component 3*T else if p=7 then component 7*component 13
  else if p=13 then component 13 else if p=a then min (sparseWeight rows p) (component p*envelope K)
  else sparseWeight rows p

theorem seed_bounds {rows : List WeightRow} {T : ℚ} {a K p : ℕ} (tl : 1≤T) (tu : T≤3/2)
    (kl : 2≤K) (pl : 2≤p) :
    component p≤seedWeight rows T a K p ∧ seedWeight rows T a K p≤envelope p := by
  have orig := sparse_bounds rows pl
  have bc : 1≤envelope K := (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(K:ℚ))).trans (one_add_le_B kl)
  unfold seedWeight
  split_ifs with e3 e7 e13 ea
  · subst p; norm_num [component,envelope] at * <;> constructor <;> linarith
  · subst p; norm_num [component,envelope]
  · subst p;exact ⟨le_rfl,orig.1.trans orig.2⟩
  · exact ⟨le_min orig.1 (le_mul_of_one_le_right (by dsimp [component];positivity) bc),(min_le_left ..).trans orig.2⟩
  · exact orig

theorem seed_thirteen {e : ℕ} (res : e%4=2) : 13∣1+5^e := by
  let j := e/4
  have eq : e=2*(2*j+1) := by dsimp [j];omega
  rw [eq,pow_mul,Nat.add_comm]
  exact (show 13∣5^2+1 by decide).trans (by simpa only [one_pow] using
    (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^2) 1)

theorem seed_steps {n q a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (rows : List WeightRow) (missing : q∉simple n) (valid : validRows rows q=true)
    (T : ℚ) (tl : 1≤T) (tu : T≤3/2) (kl : 2≤K)
    (source : ∀ p∈simple n, 3∣p+1 → seedWeight rows T a K p≤T)
    (extra : ∀ p∈simple n, a∣p+1 → K≤p) :
    ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤d) →
      seedWeight rows T a K c≠envelope c → component c*seedWeight rows T a K p≤seedWeight rows T a K c := by
  intro p pm c cm dv least diff
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,s7,s8⟩ := facts hP (hK5 _) E
  have seed := seed_thirteen res
  have root := s7 13 (by decide) (by decide) (by decide) seed
  have nn : 0≤component c := by dsimp [component];positivity
  by_cases c3 : c=3
  · subst c;rw [show seedWeight rows T a K 3=component 3*T by simp [seedWeight]]
    exact mul_le_mul_of_nonneg_left (source p pm dv) nn
  by_cases c7 : c=7
  · subst c
    have eq := s3 7 (by decide) (by decide) (by decide) p pm 13 root dv (by decide)
    subst p;simp [seedWeight]
  by_cases c13 : c=13
  · subst c;exact (s8 13 (by decide) (by decide) (by decide) seed p pm dv).elim
  have cp := hP c cm
  have pp := hP p pm
  have twice := two_mul_le cp.1 cp.2 pp.1 pp.2 dv
  have p3 : p≠3 := by intro eq;subst p;have := cp.1.two_le;omega
  have p7 : p≠7 := by
    rintro rfl
    have cd : c∣2^3 := dv
    exact cp.2 ((Nat.prime_dvd_prime_iff_eq cp.1 Nat.prime_two).mp (cp.1.dvd_of_dvd_pow cd))
  have oldp : seedWeight rows T a K p≤sparseWeight rows p := by
    rw [seedWeight,if_neg p3,if_neg p7]
    split_ifs with eq _
    · subst p;exact (sparse_bounds rows (by decide : 2≤13)).1
    · exact min_le_left ..
    · exact le_rfl
  have ordinary : component c*seedWeight rows T a K p≤sparseWeight rows c := by
    by_cases sat : sparseWeight rows c=envelope c
    · rw [sat];exact (mul_le_mul_of_nonneg_left (oldp.trans (sparse_bounds rows pp.1.two_le).2) nn).trans (B_step cp.1.two_le twice)
    exact (mul_le_mul_of_nonneg_left oldp nn).trans (sparse_ordinary_step h hs missing rows valid p pm c cm c3 dv least sat)
  conv_rhs => rw [seedWeight,if_neg c3,if_neg c7,if_neg c13]
  split_ifs with eq
  · subst c
    exact le_min ordinary (mul_le_mul_of_nonneg_left ((seed_bounds tl tu kl pp.1.two_le).2.trans (B_anti kl (extra p pm dv))) nn)
  · exact ordinary

end FiveLeafProduct
