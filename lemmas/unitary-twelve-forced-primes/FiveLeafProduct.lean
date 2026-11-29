import UnitaryLowValuation

/- The next three geometric-product bounds are by @adammcarter, reproduced
from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1. The
rectangle bound below combines the two exponent directions for kernel 5. -/
namespace FiveLeafProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem zleaf_bound {z : ℕ} (hz : 4 ≤ z) (i : ℕ) (hi : 1 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ i) / ((z : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ z ^ j := fun j hj => by
    calc 4 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ j) / ((z : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ z ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ z ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := z) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

def envelope (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

/-- A uniform tail for the two-exponent, summed over J possible five-exponents. -/
theorem wide_tail {T J : ℕ} (tbig : 3≤2^T) (L : Finset ℕ)
    (form : ∀ q∈L, ∃ k j : ℕ, T<k ∧ j<J ∧ q+1=2^k*5^j) :
    (∏ q∈L,envelope q) ≤ ((2:ℚ)^T/((2:ℚ)^T-2))^J := by
  classical
  choose! k j spec using form
  rw [←Finset.prod_fiberwise_of_maps_to (g:=j) (t:=Finset.range J)
    (fun q qm => Finset.mem_range.mpr (spec q qm).2.1)]
  let u := 2^T
  have fiber (a : ℕ) (am : a∈Finset.range J) :
      (∏ q∈L.filter (fun q => j q=a),envelope q) ≤ (2:ℚ)^T/((2:ℚ)^T-2) := by
    have lo : u≤u*5^a := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : 3≤u*5^a := tbig.trans lo
    have bound := fiber_bound hu (L.filter (fun q => j q=a)) (by
      intro q qm
      obtain ⟨mem,ja⟩ := Finset.mem_filter.mp qm
      obtain ⟨tk,_,eq⟩ := spec q mem
      refine ⟨k q-T,by omega,?_⟩
      rw [eq,ja,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
      )
    have cap : (u:ℚ) ≤ ↑(u*5^a) := by exact_mod_cast lo
    have pos : (3:ℚ)≤u := by exact_mod_cast tbig
    have uc : (u:ℚ)=(2:ℚ)^T := by simp [u]
    rw [←uc]
    exact bound.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith)
  have pos (a : ℕ) (am : a∈Finset.range J) :
      0≤ ∏ q∈L.filter (fun q => j q=a),envelope q := by
    apply Finset.prod_nonneg
    intro q qm
    obtain ⟨mem,_⟩ := Finset.mem_filter.mp qm
    obtain ⟨tk,_,eq⟩ := spec q mem
    have size := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt tk)
    have wide := Nat.le_mul_of_pos_right (2^(k q)) (by positivity : 0<5^(j q))
    exact B_nonneg (by omega)
  simpa only [Finset.prod_const,Finset.card_range] using Finset.prod_le_prod pos fiber

/-- Bound any finite set of smooth prime successors from a finite rectangle,
with a rational error bound for both infinite tails. -/
theorem rectangle {T J : ℕ} (tbig : 3≤2^T) (jpos : 1≤J) (L K : Finset ℕ) (β : ℕ → ℚ)
    (form : ∀ q∈L, ∃ t a : ℕ, 1≤t ∧ q+1=2^t*5^a)
    (small : ∀ q∈L, ∀ t a : ℕ, t≤T → a<J → q+1=2^t*5^a → q∈K)
    (pos : ∀ q∈L, 0≤β q) (cap : ∀ q∈L, β q≤envelope q) (unused : ∀ q∈K, 1≤β q) :
    (∏ q∈L,β q) ≤ (∏ q∈K,β q) * ((2:ℚ)^T/((2:ℚ)^T-2))^J * ((5:ℚ)^J/((5:ℚ)^J-3)) := by
  classical
  choose! t a spec using form
  let A := L.filter (fun q => a q<J)
  let B := L.filter (fun q => ¬a q<J)
  let S := A.filter (fun q => t q≤T)
  let W := A.filter (fun q => ¬t q≤T)
  have ab : (∏q∈A,β q)*(∏q∈B,β q)=∏q∈L,β q := Finset.prod_filter_mul_prod_filter_not .. 
  have sw : (∏q∈S,β q)*(∏q∈W,β q)=∏q∈A,β q := Finset.prod_filter_mul_prod_filter_not ..
  have sb : S⊆K := by
    intro q sm
    obtain ⟨am,tm⟩ := Finset.mem_filter.mp sm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp am
    exact small q lm _ _ tm jm (spec q lm).2
  have ss := Finset.prod_le_prod_of_subset_of_one_le (f:=β) sb
    (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1) (fun q qm _ => unused q qm)
  have wb : (∏q∈W,β q) ≤ ((2:ℚ)^T/((2:ℚ)^T-2))^J := by
    apply le_trans (Finset.prod_le_prod (g:=envelope)
      (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
      (fun q qm => cap q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1))
    apply wide_tail tbig
    intro q qm
    obtain ⟨am,tm⟩ := Finset.mem_filter.mp qm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp am
    exact ⟨t q,a q,by omega,jm,(spec q lm).2⟩
  have bb : (∏q∈B,β q) ≤ (5:ℚ)^J/((5:ℚ)^J-3) := by
    apply le_trans (Finset.prod_le_prod (g:=envelope) (fun q qm => pos q (Finset.mem_filter.mp qm).1)
      (fun q qm => cap q (Finset.mem_filter.mp qm).1))
    apply zleaf_bound (by decide : 4≤5) J jpos
    intro q qm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp qm
    exact ⟨t q,a q,(spec q lm).1,by omega,(spec q lm).2⟩
  rw [←ab,←sw]
  have spos := Finset.prod_nonneg (s:=S) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
  have wpos := Finset.prod_nonneg (s:=W) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
  have bpos := Finset.prod_nonneg (s:=B) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp qm).1)
  exact mul_le_mul (mul_le_mul ss wb wpos (spos.trans ss)) bb bpos (mul_nonneg (spos.trans ss) (wpos.trans wb))

end FiveLeafProduct
