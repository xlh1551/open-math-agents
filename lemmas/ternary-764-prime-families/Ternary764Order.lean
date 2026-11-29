import EvenFiveGenericOrders
import FermatClosureLucas
open Finset
namespace Ternary764
set_option maxRecDepth 12000

def cofactor : ℕ := 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601

theorem seed_eq : 3^764+1=82*cofactor := by decide +kernel
theorem coprime_small : cofactor.Coprime 82 := by decide +kernel
theorem big : 1<cofactor := by decide +kernel

theorem exact_order {q : ℕ} (qp : q.Prime) (qc : q∣cofactor) : orderOf (3:ZMod q)=1528 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact (Nat.Prime 191) := ⟨by norm_num⟩
  have not82 : ¬q∣82 := fun div => qp.not_dvd_one (coprime_small ▸ Nat.dvd_gcd qc div)
  have q2 : q≠2 := fun eq => not82 (eq ▸ (by decide : 2∣82))
  have seed := qc.trans (seed_eq ▸ dvd_mul_left cofactor 82 : cofactor∣3^764+1)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at z
  have changeBase : (81:ZMod q)^(191:ℕ)=(3:ZMod q)^(764:ℕ) := by
    rw [show (81:ZMod q)=(3:ZMod q)^4 by norm_num,←pow_mul]
  have kill : (-(81:ZMod q))^191=1 := by
    rw [(show Odd 191 by decide).neg_pow,changeBase];linear_combination -z
  have nontrivial : -(81:ZMod q)≠1 := fun eq => not82 ((ZMod.natCast_eq_zero_iff 82 q).mp (by push_cast;linear_combination -eq))
  have ord := orderOf_eq_prime kill nontrivial
  have sign : orderOf (-1:ZMod q)=2 := by simp [orderOf_neg_one,ringChar.eq (ZMod q) q,q2]
  have co : (orderOf (-1:ZMod q)).Coprime (orderOf (-(81:ZMod q))) := by rw [ord,sign];decide
  have full := (Commute.all (-1:ZMod q) (-81)).orderOf_mul_eq_mul_orderOf_of_coprime co
  have base : orderOf ((3:ZMod q)^(2^2))=2*191 := by
    rw [show (3:ZMod q)^(2^2)=81 by norm_num]
    simpa only [neg_mul_neg,one_mul,sign,ord] using full
  exact EvenFiveOrders.lift_order (3:ZMod q) 2 191 base

theorem progression {q : ℕ} (qp : q.Prime) (qc : q∣cofactor) : 1528∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have no : ¬3∣cofactor := by decide +kernel
  have nz : (3:ZMod q)≠0 := fun eq => no (((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using eq))) ▸ qc)
  rw [←exact_order qp qc]
  exact ZMod.orderOf_dvd_card_sub_one nz

def test (b : ℕ) : Bool := (List.range 256).all fun j =>
  let k := 256*b+j
  decide (k=0 ∨ cofactor%(1528*k+1)≠0)
theorem pass {b : ℕ} (ok : test b=true) {j : ℕ} (jb : j<256) (pos : 0<256*b+j) :
    ¬(1528*(256*b+j)+1)∣cofactor := by
  have val := of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr jb))
  exact fun dv => (val.resolve_left (Nat.ne_of_gt pos)) (Nat.mod_eq_zero_of_dvd dv)

def Span (a b : ℕ) := ∀ i : ℕ, a ≤ i → i < b → test i=true
theorem extend (a b c : ℕ) (u : Span a b) (v : Span b c) : Span a c :=
  fun i lo hi => if h:i<b then u i lo h else v i (by omega) hi

end Ternary764
