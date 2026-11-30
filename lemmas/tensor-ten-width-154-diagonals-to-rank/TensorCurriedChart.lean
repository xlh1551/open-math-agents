import TensorSharedBinary
namespace TensorCurriedChart
open Finset LinearMap Matrix Function TensorModularMinor
abbrev K := ZMod 2
abbrev Params (a b c r : ℕ) := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)
variable {a b c r : ℕ}

noncomputable def jac (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K) :
    (Params a b c r → K) →ₗ[K] (Fin a → Fin b → Fin c → K) where
  toFun u i j k := ∑p, (u (p,.inl i)*(y p j*z p k) + x p i*(u (p,.inr (.inl j))*z p k) +
    x p i*(y p j*u (p,.inr (.inr k))))
  map_add' u v := by
    funext i j k
    simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    abel
  map_smul' s u := by
    funext i j k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro p _
    ring

variable (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
theorem first_mem (p : Fin r) (w : Fin a → K) :
    (fun i j k => w i * y p j * z p k)∈range (jac x y z) := by
  refine ⟨fun (t,l) => if t=p then l.elim w (fun _ => 0) else 0,?_⟩
  funext i j k
  simp [jac,ite_mul,mul_assoc]

theorem middle_mem (p : Fin r) (v : Fin b → K) :
    (fun i j k => x p i * v j * z p k)∈range (jac x y z) := by
  refine ⟨fun (t,l) => if t=p then l.elim (fun _ => 0) (Sum.elim v (fun _ => 0)) else 0,?_⟩
  funext i j k
  simp [jac,ite_mul,mul_ite,mul_assoc]

theorem last_mem (p : Fin r) (u : Fin c → K) :
    (fun i j k => x p i * y p j * u k)∈range (jac x y z) := by
  refine ⟨fun (t,l) => if t=p then l.elim (fun _ => 0) (Sum.elim (fun _ => 0) u) else 0,?_⟩
  funext i j k
  simp [jac,ite_mul,mul_ite,mul_assoc]

noncomputable def lift {d : ℕ} (w : Fin r → Fin d → K) (p : Fin r) (i : Fin d) : ℤ := (w p i).val

theorem spans_complex (onto : Function.Surjective (jac x y z)) :
    ∀T : Fin a → Fin b → Fin c → ℂ, ∃u : Fin r → Fin a → ℂ, ∃v : Fin r → Fin b → ℂ,
      ∃w : Fin r → Fin c → ℂ, ∀i j k, T i j k=∑p,
        (u p i * (lift y p j * lift z p k) + lift x p i * (v p j * lift z p k) +
          lift x p i * (lift y p j * w p k)) := by
  let A:=tangentMatrix (lift x) (lift y) (lift z)
  have ontoK : Function.Surjective (A.map (Int.castRingHom K)).mulVec := by
    intro T
    obtain ⟨u,hu⟩:=onto (fun i j k => T (i,j,k))
    refine ⟨u,?_⟩
    funext ijk
    obtain ⟨i,j,k⟩:=ijk
    have e:=congrFun (congrFun (congrFun hu i) j) k
    change _=T (i,j,k)
    rw [←e]
    simp [A,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,
      tangentMatrix,Matrix.map_apply,apply_ite,jac,lift,mul_comm,mul_left_comm,mul_assoc,add_assoc]
  intro T
  obtain ⟨h,hh⟩:=TensorSharedBinary.complex_of_binary A ontoK (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨(fun p i => h (p,.inl i)),(fun p j => h (p,.inr (.inl j))),(fun p k => h (p,.inr (.inr k))),?_⟩
  intro i j k
  have e:=congrFun hh (i,j,k)
  rw [←e]
  simp [A,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,
    tangentMatrix,Matrix.map_apply,apply_ite,mul_comm,mul_left_comm,mul_assoc,add_assoc]
end TensorCurriedChart
#print axioms TensorCurriedChart.spans_complex
