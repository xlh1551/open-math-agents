import UnitaryFixedCollision
namespace UnitaryFixedSupport

def factorRatio (x : ℕ) : ℚ := (x+1:ℕ)/ (x:ℚ)

def coreRatio (z a e : ℕ) : ℚ := factorRatio (2^a)*factorRatio (z^e)

private theorem ratio_antitone {x y : ℕ} (xp : 0<x) (lt : x<y) : factorRatio y<factorRatio x := by
  have px : 0<(x:ℚ) := by exact_mod_cast xp
  have py : 0<(y:ℚ) := by exact_mod_cast xp.trans lt
  unfold factorRatio
  rw [div_lt_div_iff₀ py px]
  push_cast
  nlinarith only [show (x:ℚ)<y by exact_mod_cast lt]

private theorem ratio_pos {x : ℕ} (xp : 0<x) : 0<factorRatio x := by
  unfold factorRatio;positivity

theorem cross_product {z a b e f : ℕ} (zp : 0<z) :
    coreRatio z a e=coreRatio z b f ↔
    (2^a+1)*(z^e+1)*(2^b*z^f)=(2^b+1)*(z^f+1)*(2^a*z^e) := by
  unfold coreRatio factorRatio
  rw [div_mul_div_comm,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

private theorem smaller_impossible {z a b e f : ℕ} (zl : 5≤z) (zo : Odd z) (ap : 0<a)
    (lt : a<b) (same : coreRatio z a e=coreRatio z b f) : False := by
  have zp : 0<z := by omega
  have zz : 1<z := by omega
  have d2 := ratio_antitone (by positivity : 0<2^a) (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) lt)
  have fe : f<e := by
    by_contra! ne
    have weak : factorRatio (z^f)≤factorRatio (z^e) := by
      rcases eq_or_lt_of_le ne with rfl|sm
      · rfl
      · exact (ratio_antitone (pow_pos zp _) (Nat.pow_lt_pow_right zz sm)).le
    exact (mul_lt_mul_of_pos_right d2 (ratio_pos (pow_pos zp f)) |>.trans_le
      (mul_le_mul_of_nonneg_left weak (ratio_pos (by positivity)).le)).ne same.symm
  let j := b-a
  have jp : 0<j := by dsimp [j];omega
  have B : 2^b=2^j*2^a := by rw [←pow_add,show j+a=b by dsimp [j];omega]
  have E : z^e=z^f*z^(e-f) := by rw [←pow_add,show f+(e-f)=e by omega]
  have cross := (cross_product zp).mp same
  apply no_collision zl zo ap jp fe
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a*z^f)
  calc
    _ = (2^a+1)*(z^e+1)*(2^b*z^f) := by rw [B];ring
    _ = (2^b+1)*(z^f+1)*(2^a*z^e) := cross
    _ = _ := by rw [B];conv_lhs => rw [E]
                ring

/-- At a fixed odd base at least five, the two prime-power factors in the
unitary abundancy determine both exponents as soon as the binary one is positive. -/
theorem injective_core {z a b e f : ℕ} (zl : 5≤z) (zo : Odd z) (ap : 0<a) (bp : 0<b)
    (same : coreRatio z a e=coreRatio z b f) : a=b ∧ e=f := by
  have eq : a=b := by
    rcases lt_trichotomy a b with lt|eq|lt
    · exact (smaller_impossible zl zo ap lt same).elim
    · exact eq
    · exact (smaller_impossible zl zo bp lt same.symm).elim
  subst b
  have fixed := mul_left_cancel₀ (ratio_pos (by positivity : 0<2^a)).ne' same
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy e f with lt|eq|lt
  · exact ((ratio_antitone (by positivity) (Nat.pow_lt_pow_right (by omega : 1<z) lt)).ne fixed.symm).elim
  · exact eq
  · exact ((ratio_antitone (by positivity) (Nat.pow_lt_pow_right (by omega : 1<z) lt)).ne fixed).elim

end UnitaryFixedSupport
