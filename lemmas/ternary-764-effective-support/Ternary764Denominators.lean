import Ternary764Tuples
open Finset
namespace Ternary764

private theorem ratio_tail (s : Finset ℕ) {x : ℕ} (xp : 0<x) (lower : ∀ i ∈ s, x ≤ i) :
    (x:ℚ)*((∏i∈s,ratio i)-1) ≤ 2^s.card-1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s nq ih =>
    have low : ∀ i ∈ s, x ≤ i := fun i im => lower i (Finset.mem_insert_of_mem im)
    have iq := lower q (Finset.mem_insert_self ..)
    have qp := xp.trans_le iq
    have qpos : (0:ℚ)<q := by exact_mod_cast qp
    have div : (x:ℚ)/q≤1 := (div_le_one qpos).mpr (by exact_mod_cast iq)
    let P : ℚ := ∏i∈s,ratio i
    have upper : P ≤ (2:ℚ)^s.card := by
      have term : ∀ i ∈ s, ratio i ≤ 2 := by
        intro i im
        have hn : 1 ≤ i := xp.trans_le (low i im)
        have hp : (1 : ℚ) ≤ i := by exact_mod_cast hn
        have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hp
        unfold ratio
        norm_num at hh
        rw [one_div]
        linarith
      calc
        _ ≤ ∏ _i ∈ s, (2 : ℚ) := Finset.prod_le_prod (fun i _ => by unfold ratio; positivity) term
        _ = _ := by simp
    have ppos : 0≤P := Finset.prod_nonneg fun _ _ => by unfold ratio;positivity
    have gain : ((x:ℚ)/q)*P ≤ 2^s.card :=
      (mul_le_mul_of_nonneg_right div ppos).trans (by simpa using upper)
    rw [Finset.prod_insert nq,Finset.card_insert_of_notMem nq,pow_succ]
    change (x:ℚ)*(ratio q*P-1)≤_
    have expand : (x:ℚ)*(ratio q*P-1)=(x:ℚ)*(P-1)+(x/q)*P := by unfold ratio;ring
    rw [expand]
    have old := ih low
    change (x:ℚ)*(P-1)≤_ at old
    linarith

theorem minimum_denominator {C z : ℕ} (s : Finset ℕ) (ne : s.Nonempty) (cp : 0<C)
    (pos : ∀ i ∈ s, 0 < i) (integral : (C:ℚ)*(∏i∈s,ratio i)=z) :
    s.min' ne + 1 ≤ C*2^s.card := by
  let x := s.min' ne
  have xp : 0<x := pos x (s.min'_mem ne)
  have sum := ratio_tail s xp (fun i im => s.min'_le i im)
  have gt : (1:ℚ)<∏i∈s,ratio i := by
    obtain ⟨u,um⟩ := ne
    have rest : (1:ℚ)≤∏i∈s.erase u,ratio i := Finset.one_le_prod fun i _ => le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/i)
    have rp : (1:ℚ)<ratio u := by
      have uu : (0:ℚ)<u := by exact_mod_cast pos u um
      exact lt_add_of_pos_right 1 (one_div_pos.mpr uu)
    rw [←Finset.mul_prod_erase s ratio um]
    exact rp.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left rest (zero_le_one.trans rp.le))
  have cpos : (0:ℚ)<C := by exact_mod_cast cp
  have zz : C<z := by exact_mod_cast (show (C:ℚ)<z by rw [←integral]; nlinarith)
  have zz' : (C:ℚ)+1≤z := by exact_mod_cast zz
  have low : (x:ℚ)≤x*((z:ℚ)-C) := by nlinarith [mul_nonneg (show (0:ℚ)≤x by positivity) (sub_nonneg.mpr zz')]
  have bound := mul_le_mul_of_nonneg_left sum cpos.le
  have xbound : (x:ℚ)≤(C:ℚ)*(2^s.card-1) := by rw [←integral] at low; nlinarith
  change x+1≤_
  have h : (1:ℚ)≤C := by exact_mod_cast cp
  exact_mod_cast (show (x:ℚ)+1≤(C:ℚ)*2^s.card by nlinarith)

theorem denominator_bound (m n : ℕ) {C z e : ℕ} (s : Finset ℕ) (budget : n≤m)
    (len : s.card≤n) (cp : 0<C) (cap : C≤2^e) (pos : ∀ q ∈ s, 0 < q)
    (integral : (C:ℚ)*(∏q∈s,ratio q)=z) :
    ∀ q ∈ s, q ≤2^((e+m)*2^n) := by
  induction n generalizing C e z s with
  | zero =>
    have empty := Finset.card_eq_zero.mp (Nat.le_zero.mp len)
    simp [empty]
  | succ n ih =>
    intro q qm
    let x := s.min' ⟨q,qm⟩
    have xm : x∈s := s.min'_mem _
    have xp := pos x xm
    have xb := minimum_denominator s ⟨q,qm⟩ cp pos integral
    change x+1≤_ at xb
    have cb : x+1≤2^(e+m) := by
      rw [pow_add]
      exact xb.trans (Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide) (len.trans budget)))
    by_cases same : q=x
    · rw [same]
      have ex := Nat.le_mul_of_pos_right (e+m) (Nat.two_pow_pos (n+1))
      exact (Nat.le_succ x).trans (cb.trans (Nat.pow_le_pow_right (by decide) ex))
    have less : (s.erase x).card≤n := by have := Finset.card_erase_add_one xm;omega
    have cc : C*(x+1)≤2^(2*e+m) := by
      rw [show 2*e+m=e+(e+m) by omega,pow_add]
      exact Nat.mul_le_mul cap cb
    have scale : (x:ℚ)*ratio x=x+1 := by
      have nz : (x:ℚ)≠0 := by exact_mod_cast xp.ne'
      unfold ratio;field_simp
    have newint : ((C*(x+1):ℕ):ℚ)*(∏i∈s.erase x,ratio i)=((x*z:ℕ):ℚ) := by
      push_cast
      rw [←integral,←Finset.mul_prod_erase s ratio xm,←scale]; ring
    have got := ih (e:=2*e+m) (s.erase x) (by omega) less (Nat.mul_pos cp (Nat.succ_pos _)) cc
      (fun i im => pos i (Finset.mem_of_mem_erase im)) newint q (Finset.mem_erase.mpr ⟨same,qm⟩)
    have ee : (2*e+m+m)*2^n=(e+m)*2^(n+1) := by rw [pow_succ]; ring
    rw [←ee]
    exact got
end Ternary764
