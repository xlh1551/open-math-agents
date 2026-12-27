import TithoniaReduction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {J W L c x s : ℤ} {n m : ℕ}

theorem tth_increase (jp : 0<J) (wj : 2*J≤W) (jl : -L≤J) (n : ℕ) :
    0<tthA J W L (n+1) ∧ 0≤tthA J W L n ∧ J*tthA J W L n≤tthA J W L (n+1) := by
  induction n with
  | zero => simp [tthA,tthPair]
  | succ n ih =>
    have pos := mul_pos jp ih.1
    have first := mul_le_mul_of_nonneg_right wj ih.1.le
    have second := mul_le_mul_of_nonneg_left ih.2.2 jp.le
    have tail := mul_le_mul_of_nonneg_left jl (mul_nonneg jp.le ih.2.1)
    have le : J*tthA J W L (n+1)≤tthA J W L (n+2) := by
      rw [tth_next_a J W L (n+1),tth_next_b]
      linarith only [first,second,tail]
    exact ⟨pos.trans_le le,ih.1.le,le⟩

theorem tth_nonzero (jp : 0<J) (wj : 2*J≤W) (sp : 1<s.natAbs)
    (mp : 0<m) (quad : c^2=W*c*x+J*L*x^2)
    (cc : c=J^m-s*tthB J W L m) (xx : x=s*tthA J W L m) : x≠0 := by
  intro xz
  have sn : s≠0 := Int.natAbs_pos.mp (by omega)
  have az := (mul_eq_zero.mp (xx.symm.trans xz)).resolve_left sn
  by_cases jl : -L≤J
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
    exact (tth_increase jp wj jl n).1.ne' az
  have cz : c=0 := by rw [xz] at quad;nlinarith only [quad]
  rw [cz] at cc
  have jm := sub_eq_zero.mp cc.symm
  have fac : J^m=s^2*(-L)^m := by
    apply mul_left_cancel₀ (pow_pos jp m).ne'
    calc
      _ = (s*tthB J W L m)^2 := by rw [jm,sq]
      _ = _ := by rw [mul_pow,mul_left_comm,tth_norm,az];ring
  have dom := pow_le_pow_left₀ jp.le (show J≤ -L by omega) m
  have pos := (pow_pos jp m).trans_le dom
  have ss : (1:ℤ)<s^2 := by
    rcases le_total 0 s with hs|hs
    · have sn : 1<s := by omega
      nlinarith
    have sn : s< -1 := by omega
    nlinarith
  exact (dom.trans_lt (lt_mul_of_one_lt_left pos ss)).ne fac

theorem tth_root (jp : 0<J) (wj : 2*J≤W) (sp : 1<s.natAbs) (mp : 0<m)
    (eq : sldForm m s J W L=0) :
    ∃ c x : ℤ, x≠0 ∧ c^2=W*c*x+J*L*x^2 ∧ (J*x)^m=s*c^m := by
  let c := J^m-s*tthB J W L m
  let x := s*tthA J W L m
  have quad := tth_quad (c:=c) (x:=x) eq rfl rfl
  have nz := tth_nonzero jp wj sp mp quad rfl rfl
  refine ⟨c,x,nz,quad,?_⟩
  apply mul_right_cancel₀ nz
  rw [mul_pow,mul_assoc s,tth_power quad m,pow_succ]
  unfold c x
  ring

#print axioms tth_increase
#print axioms tth_nonzero
#print axioms tth_root

end FiveSeedForest
