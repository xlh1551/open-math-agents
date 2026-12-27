import AndromedaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {M j p t q u J d x y : ℕ}

def anmHits (M j p t J : ℕ) : Finset ℕ :=
  (Icc 1 J).filter fun i => M*i ≡ t*(M*j+1) [MOD p]

theorem anm_cong (pp : p.Prime) (pm : ¬p∣M)
    (hx : x∈anmHits M j p t J) (hy : y∈anmHits M j p t J) : x ≡ y [MOD p] :=
  Nat.ModEq.cancel_left_of_coprime (pp.coprime_iff_not_dvd.mpr pm)
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem anm_bound {T : Finset ℕ} (dp : 0<d) (top : ∀ i∈T,i≤J)
    (same : ∀ i∈T,∀ k∈T,i ≡ k [MOD d]) :
    (T.card:ℚ) ≤ (J:ℚ)/d+1 := by
  have count : T.card ≤ (range (J/d+1)).card := by
    apply card_le_card_of_injOn (fun i : ℕ => i/d)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (top i hi)))
    intro i hi k hk eq
    exact (Nat.modEq_iff_eq_of_div_eq eq).mp (same i hi k hk)
  rw [card_range] at count
  have floor : ((J/d:ℕ):ℚ)≤(J:ℚ)/d := by
    apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℚ)<d)).mpr
    exact_mod_cast Nat.div_mul_le_self J d
  exact (show (T.card:ℚ) ≤ ((J/d:ℕ):ℚ)+1 by exact_mod_cast count).trans
    (add_le_add floor le_rfl)

theorem anm_upper (pp : p.Prime) (pm : ¬p∣M) :
    ((anmHits M j p t J).card:ℚ) ≤ (J:ℚ)/p+1 :=
  anm_bound pp.pos (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
    (fun _ h _ k => anm_cong pp pm h k)

theorem anm_joint (pp : p.Prime) (pm : ¬p∣M) (qq : q.Prime) (qm : ¬q∣M) (ne : p≠q) :
    ((anmHits M j p t J ∩ anmHits M j q u J).card:ℚ) ≤ (J:ℚ)/(p*q)+1 := by
  rw [←Nat.cast_mul]
  apply anm_bound (Nat.mul_pos pp.pos qq.pos)
  · exact fun _ h => (mem_Icc.mp (mem_filter.mp (mem_inter.mp h).1).1).2
  intro i hi k hk
  obtain ⟨a,b⟩ := mem_inter.mp hi
  obtain ⟨c,e⟩ := mem_inter.mp hk
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes pp qq).mpr ne)).mp
    ⟨anm_cong pp pm a c,anm_cong qq qm b e⟩

theorem anm_representative (pp : p.Prime) (pm : ¬p∣M) (j t : ℕ) :
    ∃ a : ℕ, 0<a ∧ a≤p ∧ M*a ≡ t*(M*j+1) [MOD p] := by
  let : Fact p.Prime := ⟨pp⟩
  let w : ZMod p := (↑(t*(M*j+1):ℕ))/(M:ZMod p)-1
  have nz : (M:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp pm
  refine ⟨w.val+1,by omega,ZMod.val_lt w,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  unfold w
  rw [sub_add_cancel,mul_div_cancel₀ _ nz]

theorem anm_lower (pp : p.Prime) (pm : ¬p∣M) :
    (J:ℚ)/p-1 ≤ ((anmHits M j p t J).card:ℚ) := by
  obtain ⟨a,pos,le,hit⟩ := anm_representative pp pm j t
  have count : (range (J/p)).card ≤ (anmHits M j p t J).card := by
    apply card_le_card_of_injOn (fun i : ℕ => a+i*p)
    · intro i hi
      have h := (Nat.le_div_iff_mul_le pp.pos).mp (show i+1≤J/p from mem_range.mp hi)
      rw [add_mul,one_mul] at h
      change a+i*p ∈ anmHits M j p t J
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      have same : a+i*p ≡ a [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_mul_left p i)
      exact (same.mul_left M).trans hit
    intro i _ k _ eq
    exact Nat.eq_of_mul_eq_mul_right pp.pos (Nat.add_left_cancel eq)
  rw [card_range] at count
  have endpt : J≤((anmHits M j p t J).card+1)*p :=
    (Nat.lt_mul_div_succ J pp.pos).le.trans (by
      rw [Nat.mul_comm p]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right count 1))
  rw [sub_le_iff_le_add]
  apply (div_le_iff₀ (by exact_mod_cast pp.pos : (0:ℚ)<p)).mpr
  exact_mod_cast endpt

#print axioms anm_cong
#print axioms anm_bound
#print axioms anm_upper
#print axioms anm_joint
#print axioms anm_representative
#print axioms anm_lower

end FiveSeedForest
