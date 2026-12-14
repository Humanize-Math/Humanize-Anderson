import FixedMass.PhysicalMarkedMeanUpwardNorm
import FixedMass.PhysicalMarkedMeanRelativeSource

/-! Weighted estimates of the actual mixed upward and two-mean sources
in the marked mean equation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem exists_relativeResidualConnector_weightedL1_le {α : ℝ} (hα : 0 ≤ α) (hα' : α < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → 0 < r →
      uvWeightedL1 volume (uvScaledExteriorWeight (L := 1) r 8)
        (fun z : Fin 1 → UnitTorus => physicalResidualConnector m α (r^2) (z 0)) ≤ C*r^2 := by
  obtain ⟨D,hD,hHeat⟩ := compactTorusHeat4_scaled_weighted 8
  refine ⟨2*D*(2:ℝ)^8,by positivity,?_⟩
  intro m r hm hr
  let θ := smoothingResidualTime α (r^2)
  let K := physicalResidualConnector m α (r^2)
  let w := uvScaledRelativeWeight (L := 1) r 8
  have hθ : 0 < θ := smoothingResidualTime_pos hα' (sq_pos_of_pos hr)
  have hθr : θ ≤ r^2 := mul_le_of_le_one_left (sq_nonneg r) (sub_le_self 1 (by positivity))
  let e := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique (volume : Measure UnitTorus) (Fin 1)
  have hW (z : Fin 1 → UnitTorus) : uvScaledExteriorWeight r 8 z = w (e z) := by
    let b := Fin.cons (α := fun _ => UnitTorus) 0 z
    have hDiam : uvVertexDiameter b = dist (z 0) 0 := by
      apply le_antisymm
      · apply Finset.sup'_le
        rintro ⟨i,j⟩ _
        fin_cases i <;> fin_cases j <;> simp [b,dist_comm (0:UnitTorus) (z 0)]
      · exact Finset.le_sup' (fun p : Fin 2 × Fin 2 => dist (b p.1) (b p.2)) (Finset.mem_univ (1,0))
    unfold uvScaledExteriorWeight w uvScaledRelativeWeight
    rw [hDiam]
    rfl
  have hEq : uvWeightedL1 volume (uvScaledExteriorWeight (L := 1) r 8)
      (fun z : Fin 1 → UnitTorus => K (z 0)) = ∫ y,w y*‖K y‖ := by
    unfold uvWeightedL1
    simp only [hW]
    exact he.integral_comp' (fun y => w y*‖K y‖)
  change uvWeightedL1 volume (uvScaledExteriorWeight r 8) (fun z : Fin 1 → UnitTorus => K (z 0)) ≤ _
  rw [hEq]
  have hK (y : UnitTorus) : ‖K y‖ ≤ (2*r^2)*compactTorusHeat4 1 θ y := by
    have hExp : Real.exp (-(r^2*m)) ≤ 1 := Real.exp_le_one_iff.2
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hm))
    have hPos : 0 ≤ 2*r^2*Real.exp (-(r^2*m)) := by positivity
    have hPy : 0 ≤ compactTorusHeat4 1 θ y := periodHeat4Real_nonneg _ _ _
    have hNorm : ‖K y‖ = (2*r^2*Real.exp (-(r^2*m)))*compactTorusHeat4 1 θ y := by
      dsimp only [K,physicalResidualConnector]
      rw [norm_mul,Complex.norm_real,Complex.norm_real]
      rw [neg_mul]
      exact congrArg₂ (· * ·) (Real.norm_of_nonneg hPos) (Real.norm_of_nonneg hPy)
    rw [hNorm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hExp) hPy
  have hw (y : UnitTorus) : 0 ≤ w y := zero_le_one.trans (uvScaledRelativeWeight_one_le hr 8 y)
  have hwC := uvScaledRelativeWeight_continuous r 8 1
  have hC : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hWI : Integrable (fun y => w y*‖K y‖) := (hwC.mul hC.norm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hHI : Integrable (fun y => w y*((2*r^2)*compactTorusHeat4 1 θ y)) :=
    (hwC.mul (continuous_const.mul (uvCompactTorusHeat4_continuous hθ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSqrt := (Real.sqrt_le_sqrt hθr).trans_eq (Real.sqrt_sq hr.le)
  have hB : (1+Real.sqrt θ/r)^8 ≤ 2^8 := pow_le_pow_left₀ (by positivity)
    (by have h := (div_le_one hr).mpr hSqrt; linarith) _
  calc
    _ ≤ ∫ y,w y*((2*r^2)*compactTorusHeat4 1 θ y) := integral_mono hWI hHI
      (fun y => mul_le_mul_of_nonneg_left (hK y) (hw y))
    _ = (2*r^2)*(∫ y,w y*compactTorusHeat4 1 θ y) := by
      simp_rw [mul_left_comm (w _) (2*r^2),integral_const_mul]
    _ ≤ (2*r^2)*(D*2^8) := mul_le_mul_of_nonneg_left ((hHeat hr hθ).trans (mul_le_mul_of_nonneg_left hB hD))
      (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
theorem exists_markedMeanRelativeSource_norm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (Z : (Fin 3 → UnitTorus) → ℂ) (A B : UnitTorus × UnitTorus → ℂ),
      Continuous Z → Continuous A → Continuous B → ∀ (leftMarked : Bool),
      let a := if leftMarked then scaledCumulantNorm 0 r (meanRelativeKernel A) else ordinaryCumulantNorm 1 r (meanRelativeKernel A)
      let b := if leftMarked then ordinaryCumulantNorm 1 r (meanRelativeKernel B) else scaledCumulantNorm 0 r (meanRelativeKernel B)
      scaledCumulantNorm 0 r (markedMeanRelativeSource Z A B (physicalResidualConnector m α (r^2))) ≤
        C*(scaledCumulantNorm (-2) r Z+a*b) := by
  obtain ⟨C,hC,hUp⟩ := exists_meanUpwardRelativeSource_marked_norm_le hα hα'
  obtain ⟨D,hD,hConn⟩ := exists_relativeResidualConnector_weightedL1_le hα.le (by linarith only [hα'])
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro m r hm hr hr₁ Z A B hZ hA hB leftMarked a b
  let K := physicalResidualConnector m α (r^2)
  let K' (z : Fin 1 → UnitTorus) := K (z 0)
  let a' := meanRelativeKernel A
  let b' := meanRelativeKernel B
  let U := meanUpwardRelativeSource Z K
  let V := relativeKernelConvolution (relativeKernelConvolution a' K') b'
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith only [hα']) (sq_pos_of_pos hr))))
  have hK' : Continuous K' := hK.comp (continuous_apply 0)
  have ha : Continuous a' := hA.comp (continuous_const.prodMk (continuous_apply 0))
  have hb : Continuous b' := hB.comp (continuous_const.prodMk (continuous_apply 0))
  have hU : Continuous U := continuous_meanUpwardRelativeSource Z K hZ hK
  have hV : Continuous V := continuous_relativeKernelConvolution (continuous_relativeKernelConvolution ha hK') hb
  have hUi : Integrable U := hU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVi : Integrable V := hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let N := uvWeightedL1 volume (uvScaledExteriorWeight (n := 1) (L := 1) r 8)
  have hN (G : (Fin 1 → UnitTorus) → ℂ) : 0 ≤ N G := by
    have h := scaledCumulantNorm_nonneg hr 0 G
    simpa only [scaledCumulantNorm,zpow_zero,one_mul,N,uvWeightedL1] using h
  have hV' : N V ≤ (N a'*(D*r^2))*N b' := by
    have h₀ := relativeKernelConvolution_weightedL1_le hr 8 ha hK'
    have h₁ := relativeKernelConvolution_weightedL1_le hr 8 (continuous_relativeKernelConvolution ha hK') hb
    exact h₁.trans (mul_le_mul_of_nonneg_right (h₀.trans (mul_le_mul_of_nonneg_left (hConn hm hr) (hN a'))) (hN b'))
  have hN0 (G : (Fin 1 → UnitTorus) → ℂ) : scaledCumulantNorm 0 r G = N G := by
    change (r ^ (0:ℤ))*(N G) = N G
    rw [zpow_zero,one_mul]
  have hNOrd (G : (Fin 1 → UnitTorus) → ℂ) : ordinaryCumulantNorm 1 r G = r^2*N G := by
    change (r ^ (4-2*(1:ℤ)))*(N G) = r^2*N G
    rw [show (4-2*(1:ℤ))=2 by decide,zpow_ofNat]
  have hBoth : scaledCumulantNorm 0 r V ≤ D*(a*b) := by
    rw [hN0]
    cases leftMarked <;> simp only [a,b,Bool.false_eq_true,if_false,if_true,hN0,hNOrd] <;>
      exact hV'.trans_eq (by change (N a'*(D*r^2))*N b' = _; ring)
  have hab : 0 ≤ a*b := by
    cases leftMarked <;> simp only [a,b,Bool.false_eq_true,if_false,if_true] <;>
      exact mul_nonneg (scaledCumulantNorm_nonneg hr _ _) (scaledCumulantNorm_nonneg hr _ _)
  change scaledCumulantNorm 0 r (fun z => U z+V z) ≤ _
  exact (scaledCumulantNorm_add_le hr 0 hUi hVi).trans ((add_le_add
    ((hUp hm hr hr₁ Z hZ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (scaledCumulantNorm_nonneg hr _ _)))
    (hBoth.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hab))).trans_eq (mul_add _ _ _).symm)

end FixedMass
