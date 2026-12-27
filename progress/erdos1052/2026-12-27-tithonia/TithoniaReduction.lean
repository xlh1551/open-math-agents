import TagetesAll

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {J W L c x s : ℤ} {n m : ℕ}

def tthPair (J W L : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | n+1 => let v := tthPair J W L n
           (W*v.1+v.2,J*L*v.1)

def tthA (J W L : ℤ) (n : ℕ) := (tthPair J W L n).1
def tthB (J W L : ℤ) (n : ℕ) := (tthPair J W L n).2

theorem tth_next_a (J W L : ℤ) (n : ℕ) :
    tthA J W L (n+1)=W*tthA J W L n+tthB J W L n := by
  simp only [tthA,tthB,tthPair]

theorem tth_next_b (J W L : ℤ) (n : ℕ) :
    tthB J W L (n+1)=J*L*tthA J W L n := by
  simp only [tthA,tthB,tthPair]

theorem tth_trace (J W L : ℤ) (n : ℕ) :
    sldSeq J W L n=W*tthA J W L n+2*tthB J W L n := by
  refine sld_induct (P:=fun i => sldSeq J W L i=W*tthA J W L i+2*tthB J W L i)
    ?_ ?_ ?_ n
  · simp [sldSeq,tthA,tthB,tthPair]
  · simp [sldSeq,tthA,tthB,tthPair]
  intro i ih ih'
  rw [sld_seq_step,ih,ih']
  simp only [tth_next_a,tth_next_b]
  ring

theorem tth_norm (J W L : ℤ) (n : ℕ) :
    J^n*(-L)^n=(tthB J W L n)^2+W*tthA J W L n*tthB J W L n-J*L*(tthA J W L n)^2 := by
  induction n with
  | zero => simp [tthA,tthB,tthPair]
  | succ n ih =>
    rw [pow_succ,pow_succ,tth_next_a,tth_next_b,mul_mul_mul_comm,ih]
    ring

theorem tth_quad (eq : sldForm m s J W L=0)
    (cc : c=J^m-s*tthB J W L m) (xx : x=s*tthA J W L m) :
    c^2=W*c*x+J*L*x^2 := by
  apply sub_eq_zero.mp
  calc
    _ = J^m*sldForm m s J W L +
        s^2*((tthB J W L m)^2+W*tthA J W L m*tthB J W L m-J*L*(tthA J W L m)^2-
          J^m*(-L)^m) := by rw [cc,xx,sldForm,tth_trace];ring
    _ = 0 := by rw [eq,tth_norm];ring

theorem tth_power (quad : c^2=W*c*x+J*L*x^2) (n : ℕ) :
    c^n*x=tthA J W L n*c*x^n+tthB J W L n*x^(n+1) := by
  induction n with
  | zero => simp [tthA,tthB,tthPair]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,tth_next_a,tth_next_b]
    simp only [pow_succ]
    linear_combination tthA J W L n*x^n*quad

#print axioms tth_next_a
#print axioms tth_next_b
#print axioms tth_trace
#print axioms tth_norm
#print axioms tth_quad
#print axioms tth_power

end FiveSeedForest
