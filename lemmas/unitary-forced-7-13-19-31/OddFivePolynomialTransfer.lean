import OddFiveDivisorCount
import Mathlib.Algebra.Polynomial.Eval.Coeff
namespace OddFiveSeeds
open Polynomial

/-- Cancel the geometric factor before taking integer absolute values. -/
theorem eval_divides_plus {b d : ℕ} (hb : 4≤b) (hd : 0<d) (F : ℤ[X])
    (hf : (X^d-1)*F ∣ X^(2*d)-1) : (F.eval (b:ℤ)).natAbs ∣ b^d+1 := by
  have div := eval_dvd (x:=(b:ℤ)) hf
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at div
  have ident : (b:ℤ)^(2*d)-1 = ((b:ℤ)^d-1)*((b:ℤ)^d+1) := by
    rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [ident] at div
  have gt : 1 < (b:ℤ)^d := one_lt_pow₀ (by exact_mod_cast (show 1<b by omega)) hd.ne'
  have dvdZ := (mul_dvd_mul_iff_left (sub_ne_zero.mpr gt.ne')).mp div
  have dvdAbs := Int.natAbs_dvd_natAbs.mpr dvdZ
  simpa only [←Nat.cast_pow,← Nat.cast_one (R:=ℤ),←Nat.cast_add,Int.natAbs_natCast] using dvdAbs

theorem root_of_eval_prime {b p : ℕ} (F : ℤ[X]) (hp : p∣(F.eval (b:ℤ)).natAbs) :
    (F.map (Int.castRingHom (ZMod p))).IsRoot (b:ZMod p) := by
  have div : (p:ℤ)∣F.eval (b:ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hp)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
  have ev := eval_intCast_map (Int.castRingHom (ZMod p)) F (b:ℤ)
  simpa [Polynomial.IsRoot] using ev.trans (show (Int.castRingHom (ZMod p)) (F.eval (b:ℤ))=0 from zero)

#print axioms eval_divides_plus
#print axioms root_of_eval_prime
end OddFiveSeeds
