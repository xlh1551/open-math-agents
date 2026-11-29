import FiveLeafWeights
import Mathlib.NumberTheory.Fermat

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

structure WeightRow where
  child : ℕ
  numerator : ℕ
  cutoff : ℕ
  deriving Inhabited, Repr

def component (p : ℕ) : ℚ := 1+1/(p:ℚ)

def sparseWeight (rows : List WeightRow) (p : ℕ) : ℚ :=
  if p=3 then (4/3)*(131074/131072) else
  match rows.find? (fun r => r.child==p) with
  | none => envelope p
  | some r => min (envelope p) (max (component p) ((r.numerator:ℚ)/100000000))

def validEdge (rows : List WeightRow) (missing c p : ℕ) : Bool :=
  decide (p≤2 ∨ p=missing ∨ component c*sparseWeight rows p≤sparseWeight rows c) ||
  (List.range 255).any (fun j => let d := j+2;decide (d<p ∧ d∣p)) ||
  (List.range (min c 130)).any (fun j =>
    let d := j+2
    decide (d<c ∧ d%2=1 ∧ ¬5∣d ∧ d∣p+1))

def validRow (rows : List WeightRow) (missing : ℕ) (r : WeightRow) : Bool :=
  decide (2≤r.cutoff ∧ component r.child*envelope r.cutoff ≤ sparseWeight rows r.child) &&
  (List.range (r.cutoff/r.child+2)).all (fun j => validEdge rows missing r.child (j*r.child-1))

def validRows (rows : List WeightRow) (missing : ℕ) : Bool := rows.all (validRow rows missing)

theorem sparse_bounds (rows : List WeightRow) {p : ℕ} (large : 2≤p) :
    component p≤sparseWeight rows p ∧ sparseWeight rows p≤envelope p := by
  by_cases eq : p=3
  · subst p;norm_num [sparseWeight,envelope,component]
  have base := one_add_le_B large
  rw [sparseWeight,if_neg eq]
  split
  · exact ⟨base,le_refl _⟩
  · exact ⟨le_min base (le_max_left ..),min_le_left ..⟩

private theorem validEdge_sound {rows : List WeightRow} {missing c p : ℕ}
    (valid : validEdge rows missing c p=true) (pp : p.Prime) (odd : p≠2) (ne : p≠missing)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤d) :
    component c*sparseWeight rows p≤sparseWeight rows c := by
  rw [validEdge,Bool.or_eq_true,Bool.or_eq_true] at valid
  rcases valid with (base|fail)|other
  · rcases of_decide_eq_true base with small|wrong|bound
    · have := pp.two_le;omega
    · exact (ne wrong).elim
    · exact bound
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp fail
    obtain ⟨lt,dv⟩ := of_decide_eq_true bad
    exact (Nat.not_prime_of_dvd_of_lt dv (by omega) lt pp).elim
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp other
    obtain ⟨lt,od,nfive,dv⟩ := of_decide_eq_true bad
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by omega : j+2≠1)
    have r2 : r≠2 := by rintro rfl;omega
    have r5 : r≠5 := fun eq => nfive (eq ▸ rd)
    have enough := least r rp r2 (by simpa using r5) (rd.trans dv)
    have bound := Nat.le_of_dvd (by omega : 0<j+2) rd
    omega

theorem large_binary_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (core : 65536∣padicValNat 2 n) :
    ∀ p∈simple n, 3∣p+1 → 131073≤p := by
  have four := (by decide : 4∣65536).trans core
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨_,s2,s3,_,_,_,_,_⟩ := facts hp (hK5 _) E
  obtain ⟨q,t,qp,qr,_,qd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have qm := s2 q qp (by omega) (by simp only [Finset.mem_singleton];omega) qd
  obtain ⟨k,eq⟩ := core
  have sd : q∣(2^k)^(2^16)+1 := by rw [eq,Nat.mul_comm 65536 k,pow_mul] at qd;exact qd
  obtain ⟨j,shape⟩ := Nat.pow_pow_add_primeFactors_one_lt qp (by omega) sd
  change q=j*131072+1 at shape
  intro p pm dv
  have same := s3 3 Nat.prime_three (by decide) (by decide) p pm q qm dv (by omega)
  have := qp.two_le
  omega

theorem sparse_ordinary_step {n missing : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (abs : missing∉simple n) (rows : List WeightRow) (valid : validRows rows missing=true) :
    ∀ p∈simple n, ∀ c∈simple n, c≠3 → c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤d) →
      sparseWeight rows c≠envelope c → component c*sparseWeight rows p≤sparseWeight rows c := by
  intro p pm c cm eq dv least diff
  obtain ⟨hP,_,_⟩ := setup h hs
  have pp := hP p pm
  have bound := (sparse_bounds rows pp.1.two_le).2
  have cp := (hP c cm).1
  cases find : rows.find? (fun r => r.child==c) with
  | none => exact (diff (by simp [sparseWeight,eq,find])).elim
  | some r =>
    have mem := List.mem_of_find?_eq_some find
    have same : r.child=c := by simpa using List.find?_some find
    have ok := List.all_eq_true.mp valid r mem
    unfold validRow at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨head,table⟩ := ok
    obtain ⟨cut,top⟩ := of_decide_eq_true head
    rw [same] at top
    by_cases high : r.cutoff≤p
    · exact (mul_le_mul_of_nonneg_left (bound.trans (B_anti cut high)) (by dsimp [component];positivity)).trans top
    · obtain ⟨j,jp⟩ := dv
      have jp' : j*c=p+1 := by rw [Nat.mul_comm];exact jp.symm
      have floor : j≤r.cutoff/c := (Nat.le_div_iff_mul_le cp.pos).mpr (by omega)
      have validAt := List.all_eq_true.mp table j (List.mem_range.mpr (by rw [same];omega))
      rw [same,jp',Nat.add_sub_cancel] at validAt
      exact validEdge_sound validAt pp.1 pp.2 (fun eq => abs (eq ▸ pm)) least

theorem sparse_steps {n missing : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (source : ∀ p∈simple n, 3∣p+1 → 131073≤p)
    (abs : missing∉simple n) (rows : List WeightRow) (valid : validRows rows missing=true) :
    ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤d) →
      sparseWeight rows c≠envelope c → component c*sparseWeight rows p≤sparseWeight rows c := by
  intro p pm c cm dv least diff
  obtain ⟨hP,_,_⟩ := setup h hs
  have pp := hP p pm
  have bound := (sparse_bounds rows pp.1.two_le).2
  have cp := (hP c cm).1
  by_cases eq : c=3
  · subst c
    have top := bound.trans (B_anti (by decide : 2≤131073) (source p pm dv))
    apply (mul_le_mul_of_nonneg_left top (by norm_num [component] : 0≤component 3)).trans
    norm_num [component,sparseWeight]
  exact sparse_ordinary_step h hs abs rows valid p pm c cm eq dv least diff

end FiveLeafProduct
