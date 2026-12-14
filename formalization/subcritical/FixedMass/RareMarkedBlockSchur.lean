import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Schur's estimate for a finite orthogonal cell decomposition and the
commutator estimate for a slowly varying multiplier on those cells. -/

open scoped BigOperators

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem finite_weighted_cauchy_schwarz {I : Type*} [Fintype I] (w a : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i,w i*a i)^2 ≤ (∑ i,w i)*∑ i,w i*a i^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*a i)
  have h₁ (i : I) : Real.sqrt (w i)*(Real.sqrt (w i)*a i) = w i*a i := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hw i)]
  have h₂ (i : I) : (Real.sqrt (w i)*a i)^2 = w i*a i^2 := by
    rw [mul_pow,Real.sq_sqrt (hw i)]
  have h₃ (i : I) : (Real.sqrt (w i))^2 = w i := Real.sq_sqrt (hw i)
  simpa only [h₁,h₂,h₃] using h

theorem norm_le_of_blockSchur {𝕜 H I : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [Fintype I] (P : I → H →L[𝕜] H)
    (hProj : ∀ i, P i*P i = P i)
    (hSum : ∀ x, (∑ i,P i x) = x)
    (hSq : ∀ x, (∑ i,‖P i x‖ ^ (2 : ℕ)) = ‖x‖ ^ (2 : ℕ))
    (A : H →L[𝕜] H) (q : I → I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hBlock : ∀ i j, ‖P i*A*P j‖ ≤ q i j)
    (hRow : ∀ i, (∑ j,q i j) ≤ C) (hCol : ∀ j, (∑ i,q i j) ≤ C) :
    ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC fun x => ?_
  let a (j : I) := ‖P j x‖
  have hQ (i j : I) : 0 ≤ q i j := (norm_nonneg _).trans (hBlock i j)
  have hApply (i : I) : ‖P i (A x)‖ ≤ ∑ j,q i j*a j := by
    have h : P i (A x) = ∑ j,(P i*A*P j) x := by
      conv_lhs => rw [← hSum x]
      simp only [map_sum,ContinuousLinearMap.mul_apply]
    rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    have hP : P j (P j x) = P j x := DFunLike.congr_fun (hProj j) x
    have hB : (P i*A*P j) x = (P i*A*P j) (P j x) := by
      simp only [ContinuousLinearMap.mul_apply,hP]
    rw [hB]
    exact ((P i*A*P j).le_opNorm (P j x)).trans
      (mul_le_mul_of_nonneg_right (hBlock i j) (norm_nonneg _))
  have hCell (i : I) : ‖P i (A x)‖ ^ (2 : ℕ) ≤ C*(∑ j, q i j*(a j)^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hApply i) 2).trans ?_
    exact (finite_weighted_cauchy_schwarz (q i) a (hQ i)).trans
      (mul_le_mul_of_nonneg_right (hRow i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hQ i j) (sq_nonneg _)))
  have hSumBound : ‖A x‖ ^ (2 : ℕ) ≤ (C*‖x‖)^2 := by
    rw [← hSq (A x)]
    calc
      _ ≤ ∑ i,C*(∑ j,q i j*(a j)^2) := Finset.sum_le_sum fun i _ => hCell i
      _ = C*(∑ j,(∑ i,q i j)*(a j)^2) := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ C*(∑ j,C*(a j)^2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)) hC
      _ = _ := by
        rw [← Finset.mul_sum,show (∑ j,(a j)^2) = ‖x‖ ^ (2 : ℕ) from hSq x]
        ring
  exact le_of_sq_le_sq hSumBound (mul_nonneg hC (norm_nonneg _))

theorem norm_block_commutator_le {𝕜 H I : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (P : I → H →L[𝕜] H) (hProj : ∀ i, P i*P i = P i) (M A : H →L[𝕜] H)
    (hComm : ∀ i, P i*M = M*P i) (c : I → 𝕜) (ε : I → ℝ)
    (hCell : ∀ i, ‖(M-c i • 1)*P i‖ ≤ ε i) (i j : I) :
    ‖P i*(M*A-A*M)*P j‖ ≤ (ε i+ε j+‖c i-c j‖)*‖P i*A*P j‖ := by
  let B := P i*A*P j
  have hPi : P i*B = B := by rw [show P i*B = ((P i*P i)*A)*P j by simp only [B,mul_assoc],hProj]
  have hPj : B*P j = B := by rw [show B*P j = (P i*A)*(P j*P j) by exact mul_assoc _ _ _,hProj]
  have hMi : M*B = P i*M*A*P j := by
    rw [show M*B = (M*P i)*A*P j by simp only [B,mul_assoc],← hComm]
  have hMj : B*M = P i*A*M*P j := by
    rw [show B*M = (P i*A)*(P j*M) by exact mul_assoc _ _ _,hComm,← mul_assoc]
  have hL : ((M-c i • 1)*P i)*B = P i*M*A*P j-c i • B := by
    rw [mul_assoc,hPi,sub_mul,smul_mul_assoc,one_mul,hMi]
  have hR : B*((M-c j • 1)*P j) = P i*A*M*P j-c j • B := by
    rw [sub_mul,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,hPj,
      ← hComm j,← mul_assoc,hPj,hMj]
  have hEq : P i*(M*A-A*M)*P j =
      ((M-c i • 1)*P i)*B-B*((M-c j • 1)*P j)+(c i-c j) • B := by
    rw [hL,hR,sub_smul,mul_sub,sub_mul]
    simp only [← mul_assoc]
    abel
  have hN₁ := (norm_mul_le ((M-c i • 1)*P i) B).trans
    (mul_le_mul_of_nonneg_right (hCell i) (norm_nonneg B))
  have hN₂ := (norm_mul_le B ((M-c j • 1)*P j)).trans
    (mul_le_mul_of_nonneg_left (hCell j) (norm_nonneg B))
  rw [hEq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_smul_le _ _)).trans ?_)
  exact (add_le_add_right (add_le_add hN₁ hN₂) _).trans_eq (by ring)

end FixedMass
