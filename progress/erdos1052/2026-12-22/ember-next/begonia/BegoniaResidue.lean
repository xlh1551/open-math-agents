import AzaleaAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem bg_residue (H : RdTerminal d u g q N w r m A C a b T)
    (bp : 0<B) (gt : B<z) (cap : z≤2^p)
    (res : d*B ≡ z [MOD 2^t]) : min t m≤A+N*p := by
  have np : 0<N := by
    by_contra! no
    have sum := H.total
    rw [show N=0 by omega,zero_mul] at sum
    have := H.one
    omega
  let i := min t m
  have im : i≤m := min_le_right _ _
  have iw : i≤w := by
    have := H.half
    rcases H.side with ⟨eq,_⟩|⟨eq,_⟩ <;> omega
  have h := (res.of_dvd (pow_dvd_pow 2 (show i≤t from min_le_left _ _))).pow N
  rw [mul_pow] at h
  have zp : 0<z := by omega
  have xa := H.xa
  have ap := H.raw.ap
  have zcap : z^N≤2^(N*p) := by
    rw [mul_comm N p,pow_mul]
    exact Nat.pow_le_pow_left cap N
  have bcap := (Nat.pow_le_pow_left gt.le N).trans zcap
  have reverse : ∀ v : ℕ, 2^w∣v+d^N → v*B^N+z^N ≡ 0 [MOD 2^i] := by
    intro v hit
    refine (h.symm.add_left _).trans ?_
    rw [←add_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow 2 iw).trans hit) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  rcases H.side with ⟨_,_,rev⟩|⟨_,_,rev⟩
  · have div := Nat.modEq_zero_iff_dvd.mp (reverse a rev)
    apply (Nat.le_of_dvd (by positivity : 0<a*B^N+z^N) div).trans
    have le := Nat.mul_le_mul_right (2^(N*p)) (show a+1≤2^A from xa)
    nlinarith only [le,zcap,Nat.mul_le_mul_left a bcap]
  have link : 1+a*b ≡ 0 [MOD 2^i] := by
    rw [H.raw.link]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 im) _)
  have one := (reverse b rev).mul_left a
  have two := link.mul_right (B^N)
  rw [mul_add,←mul_assoc,mul_zero] at one
  rw [add_mul,one_mul,add_comm (B^N),zero_mul] at two
  have eq := Nat.ModEq.add_left_cancel' _ (two.trans one.symm)
  have low : B^N<a*z^N := ((Nat.pow_lt_pow_iff_left np.ne').mpr gt).trans_le
    (Nat.le_mul_of_pos_left _ ap)
  have dvd := (Nat.modEq_iff_dvd' low.le).mp eq
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt low) dvd
  exact (le.trans (Nat.sub_le _ _)).trans (Nat.mul_le_mul xa.le zcap)

theorem bg_direct (H : RdTerminal d u g q N w r m A C a b T)
    (form : e+u=2*N*u+2*w) (up : 0<u)
    (cut : min t m≤A+N*p) (long : u≤4*t) :
    u^2+4*u*r<e*(g+p)+u*max g p := by
  have half := H.half
  have tot := H.total
  have sm := H.small
  have lo := H.one
  have eg := congrArg (· *(g+p)) form
  have pg := Nat.mul_le_mul_left u (le_max_left g p)
  have pp := Nat.mul_le_mul_left u (le_max_right g p)
  rcases H.side with ⟨hw,ha,_⟩|⟨hw,ha,_⟩
  · subst w
    by_cases mt : m≤t
    · have h : u+4*r+g<2*(N*g)+2*(N*p) := by omega
      nlinarith only [eg,pp,Nat.zero_le (m*(g+p)),Nat.mul_lt_mul_of_pos_right h up]
    have h : 2*u+8*r+g<4*(N*g)+4*(N*p) := by omega
    nlinarith only [eg,pp,Nat.zero_le (m*p),Nat.mul_lt_mul_of_pos_right h up,
      Nat.mul_le_mul_right g (show u≤4*m by omega)]
  have right := congrArg (· *(g+p)) hw
  have top := Nat.mul_le_mul_right (g+p) half
  by_cases mt : m≤t
  · have h : u+4*r<2*(N*g)+2*(N*p)+g := by omega
    nlinarith only [eg,pg,right,top,Nat.mul_lt_mul_of_pos_right h up]
  have h : 2*u+8*r<4*(N*g)+4*(N*p)+g := by omega
  nlinarith only [eg,pg,right,top,Nat.zero_le (u*g),Nat.mul_lt_mul_of_pos_right h up]

theorem bg_weighted {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (bp : 0<B) (gt : B<z) (cap : z≤2^p)
    (res : d*B ≡ z [MOD 2^t]) (long : u≤4*t) :
    u^2+4*u*r<e*(g+p)+u*max g p := by
  obtain ⟨m,A,C,a,b,T,term⟩ := rd_data bad H weight qp saving
  have form : e+u=2*(bayWidth d/u+1)*u+2*(bayWidth d%u) := by
    nlinarith only [H.lower.split,Nat.mod_add_div (bayWidth d) u]
  exact bg_direct term form H.odd.pos (bg_residue term bp gt cap res) long

theorem bg_integer (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u)
    (gt : 1<z) (cap : z≤2^p) (res : d ≡ z [MOD 2^t]) (long : u≤4*t) :
    u^2<e*(g+p)+u*max g p := by
  obtain ⟨_,k,q,H,_⟩ := mu_data bad dist gap large
  have out := bg_weighted (P:=1) (Q:=1) (r:=0) bad H
    (.inl (by simpa using H.upper.le)) (by decide) (by simp)
    (by decide : 0<1) gt cap (by simpa using res) long
  simpa using out

#print axioms bg_residue
#print axioms bg_direct
#print axioms bg_weighted
#print axioms bg_integer

end FiveSeedForest
