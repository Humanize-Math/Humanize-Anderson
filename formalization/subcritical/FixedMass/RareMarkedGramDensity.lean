import FixedMass.RareMarkedActualAddition
import FixedMass.RareWeakOperator

/-! Countably many weak marked tests determine the full scalar Gram
limit of the selected physical resolvents. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 300000
set_option maxRecDepth 3000

theorem centeredMarkedGram_eq_adjoint_mul (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (p : ℕ × ℕ) :
    let T (j n : ℕ) := (U j n).operator (sample j n)
    let W := d.centeredMarkedResponse hm hα T
    let J := d.centeredMarkedGram hm hα T
    J p = (W p).adjoint*W p := by
  intro T W J
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left (𝕜 := ℝ)
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  exact (d.centeredMarkedGram_inner hm hδ hα U sample hGap p x y).symm

theorem tendsto_centeredMarkedGram_of_dense (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    (probe : ℕ → EuclideanRealL2) (hProbe : DenseRange probe) (μ : ℝ) :
    let J := d.centeredMarkedGram hm hα (fun j n => (U j n).operator (sample j n))
    (∀ i j, Tendsto (fun p => ⟪probe i,J p (probe j)⟫_ℝ)
      rareIteratedLimit (𝓝 (μ*⟪probe i,probe j⟫_ℝ))) →
    ∀ x y, Tendsto (fun p => ⟪x,J p y⟫_ℝ) rareIteratedLimit (𝓝 (μ*⟪x,y⟫_ℝ)) := by
  intro J hDense x y
  let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n))
  let C := (m+1+α⁻¹)/δ
  let B := max (C*C) |μ|
  let T : EuclideanRealL2 →L[ℝ] EuclideanRealL2 := μ • 1
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C :=
    d.centeredMarkedResponse_eventually_norm_le hm hδ hα U sample hGap
  have hBound : ∀ᶠ p in rareIteratedLimit, ‖J p‖ ≤ B := hW.mono fun p hp => by
    have hJ : J p = (W p).adjoint*W p :=
      d.centeredMarkedGram_eq_adjoint_mul hm hδ hα U sample hGap p
    have hAdj : ‖(W p).adjoint‖ ≤ C := by simpa only [LinearIsometryEquiv.norm_map] using hp
    rw [hJ]
    exact ((norm_mul_le _ _).trans (mul_le_mul hAdj hp (norm_nonneg _) ((norm_nonneg _).trans hAdj))).trans
      (le_max_left _ _)
  have hScalar (v w : EuclideanRealL2) : ⟪v,T w⟫_ℝ = μ*⟪v,w⟫_ℝ := by
    change ⟪v,(μ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) w⟫_ℝ = _
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,real_inner_smul_right]
  have hT : ‖T‖ ≤ B := by
    refine (ContinuousLinearMap.opNorm_le_bound T (abs_nonneg μ) fun v => ?_).trans (le_max_right _ _)
    change ‖(μ • (1 : EuclideanRealL2 →L[ℝ] EuclideanRealL2)) v‖ ≤ _
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,Real.norm_eq_abs]
  have hTest (i j : ℕ) : Tendsto (fun p => ⟪probe i,J p (probe j)⟫_ℝ)
      rareIteratedLimit (𝓝 ⟪probe i,T (probe j)⟫_ℝ) := by
    rw [hScalar]
    exact hDense i j
  rw [← hScalar]
  exact tendsto_weak_real_operator_from_dense rareIteratedLimit J T
    ((abs_nonneg μ).trans (le_max_right _ _)) hBound hT probe hProbe hTest x y

end RareRayleighScales
end FixedMass
