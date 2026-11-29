import OddBinaryExplicitCounts
import FermatClosureLucas
namespace OddBinaryIndices
open OddBinarySources FermatSquarefree EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

structure Rules (d : ℕ) (S : Finset ℕ) : Prop where
  root : ∀ p, p.Prime → p≠2 → p≠5 → p∣2^d+1 → p∈S
  child : ∀ {p q}, p∈S → q.Prime → q≠2 → q≠5 → q∣p+1 → q∈S
  noSquare : ∀ {p q}, p∈S → q.Prime → q≠2 → q≠5 → ¬q*q∣p+1
  noThree : ∀ {p}, p∈S → ¬3∣p+1
  parity : ∀ {p}, p∈S → p%3=1 → Odd ((p+1).factorization 2+(p+1).factorization 5)
  divisor : ∀ {z}, z%3=2 → ¬z∣2^d+1
  childDiv : ∀ {p z}, p∈S → ¬2∣z → ¬5∣z → z%3=2 → ¬z∣p+1

private theorem divisor_two {z : ℕ} (mod : z%3=2) : ∃ q, q.Prime ∧ q∣z ∧ q%3=2 := by
  obtain ⟨q,qp,qz,other⟩ := prime_factor_not_one (x:=z) (by omega) (by decide : 1<3) (by omega)
  have ne : ¬3∣q := fun h => (show ¬3∣z by omega) (h.trans qz)
  exact ⟨q,qp,qz,by omega⟩

theorem rules {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) (dd : d∣padicValNat 2 n) :
    Rules d (simple n) := by
  let m := padicValNat 2 n
  have inc := OddFiveSeeds.odd_divisor_seed (b:=2) mo dd
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨edge,rt,_,sep,_,sq,_,_⟩ := facts hp (hK5 _) E
  have seed3 : 3∣2^m+1 := by simpa only [one_pow] using mo.nat_add_dvd_pow_add_pow 2 1
  have no3 {p : ℕ} (pm : p∈simple n) := sep 3 Nat.prime_three (by decide) (by decide) seed3 p pm
  constructor
  · intro p pp p2 p5 dv
    exact rt p pp p2 (by simpa using p5) (dv.trans inc)
  · intro p q pm qp q2 q5 dv
    exact edge q qp q2 (by simpa using q5) p pm dv
  · intro p q pm qp q2 q5
    exact sq q qp q2 (by simpa using q5) p pm
  · exact fun pm => no3 pm
  · intro p pm res
    apply Nat.not_even_iff_odd.mp
    intro ev
    obtain ⟨s,sm,sr,_⟩ := (UnitarySupplierParity.source_criterion h hs pm res).mp ev
    exact no3 sm (by omega)
  · intro z mod dv
    obtain ⟨q,qp,qz,qr⟩ := divisor_two mod
    have seed := (qz.trans dv).trans inc
    have q5 : q≠5 := fun eq => five_absent mo (eq ▸ seed)
    have q2 : q≠2 := by
      rintro rfl
      have pos : m≠0 := by dsimp [m];have := Nat.odd_iff.mp mo;omega
      have di := dvd_pow_self 2 pos
      change 2∣2^m+1 at seed
      omega
    exact no3 (rt q qp q2 (by simpa using q5) seed) (by omega)
  · intro p z pm odd five mod dv
    obtain ⟨q,qp,qz,qr⟩ := divisor_two mod
    have q2 : q≠2 := fun eq => odd (eq ▸ qz)
    have q5 : q≠5 := fun eq => five (eq ▸ qz)
    exact no3 (edge q qp q2 (by simpa using q5) p pm (qz.trans dv)) (by omega)

theorem all_one_mod_six {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) (dd : d∣padicValNat 2 n) :
    d%6=1 := by
  have odd := Nat.odd_iff.mp (mo.of_dvd_nat dd)
  have red : 2^d ≡ 2^(d%6) [MOD 9] := by
    conv_lhs => rw [←Nat.mod_add_div d 6,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (Nat.ModEq.refl (2^(d%6))).mul ((show 2^6≡1 [MOD 9] by decide).pow (d/6))
  have inc := OddFiveSeeds.odd_divisor_seed (b:=2) mo dd
  rcases (show d%6=1 ∨ d%6=3 ∨ d%6=5 by omega) with done|r|r
  · exact done
  · rw [r] at red
    have v : 2^d%9=8 := red
    exact ((Nat.squarefree_iff_prime_squarefree.mp (odd_core h hs mo).square 3 Nat.prime_three)
      ((show 3*3∣2^d+1 by change 9∣2^d+1;omega).trans inc)).elim
  · rw [r] at red
    have v : 2^d%9=5 := red
    have eq : 2^d+1=3*((2^d+1)/3) := by omega
    exact ((rules h hs mo dd).divisor (z:=(2^d+1)/3) (by omega) ⟨3,eq.trans (Nat.mul_comm ..)⟩).elim

theorem binary_exponent_ne_one {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n)) :
    1<padicValNat 2 n := by
  obtain ⟨hp,_,E⟩ := setup h hs
  obtain ⟨_,rt,_,_,_,_,_,_⟩ := facts hp (hK5 _) E
  have seed3 : 3∣2^(padicValNat 2 n)+1 := by simpa only [one_pow] using mo.nat_add_dvd_pow_add_pow 2 1
  have mem := rt 3 Nat.prime_three (by decide) (by decide) seed3
  have weight := Finset.single_le_sum (f:=fun p : ℕ => (p+1).factorization 2) (fun x _ => Nat.zero_le _) mem
  have w : 2≤(3+1:ℕ).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (3+1:ℕ)≠0)).mp (by decide)
  exact (w.trans weight).trans (FourEightSupplier.simple_two_budget h hs)

theorem exact_val {q x a : ℕ} (qp : q.Prime) (pos : x≠0) (low : q^a∣x) (hi : ¬q^(a+1)∣x) :
    x.factorization q=a := by
  have l := (qp.pow_dvd_iff_le_factorization pos).mp low
  have u := mt (qp.pow_dvd_iff_le_factorization pos).mpr hi
  omega
end OddBinaryIndices
