import FixedMass.PhysicalMarkedMeanShape
import FixedMass.RareRayleighMarkedForm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The projected marked-mean clock norm is the exact remainder needed by
the selected Gram tests. A countable dense family uses compact smooth probes. -/

open Function MeasureTheory PAM4D Set TopologicalSpace
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance rareMarkedProjectedMeanUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem scaledCumulantNorm_projected_markedMean_eq_zeroMode {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t r M : ℝ} (ht : 0 < t)
    (A : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f))
    (hM : ∀ ω, ‖A ω‖ ≤ M) :
    let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P
    let e := torusOperatorMode 1 (0:Grid 4)
    let j := ∫ ω,kernelPair (A ω) e e ∂P
    (∀ a (z : UnitTorus × UnitTorus), F (a+z.1,a+z.2) = F z) →
    scaledCumulantNorm 0 r (removeCumulantDiagonal t
      (physicalRelativeCumulant P ht (fun _ : Fin 1 => A) physicalMeanEndpointOrder)) =
      ∫ y,uvScaledRelativeWeight r 8 y*‖F (0,y)-j*(compactTorusHeat4 1 (t+t) y:ℝ)‖ := by
  intro F e j hSta
  obtain ⟨B,hB,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hUniform : ∀ᵐ ω ∂P, ∀ z, ‖physicalHeatSmoothedKernel ht (A ω) z‖ ≤ B*M :=
    .of_forall fun ω z => (hHeat _ _).trans (mul_le_mul_of_nonneg_left (hM ω) hB)
  have hMass : (∫ y : UnitTorus,F (0,y)) = j :=
    integral_expectedHeatKernel_anchor_eq_zeroMode P ht A hA hUniform hSta
  rw [scaledCumulantNorm_projected_markedMean_eq P ht A]
  change (∫ y,uvScaledRelativeWeight r 8 y*
    ‖F (0,y)-(∫ z : UnitTorus,F (0,z))*(compactTorusHeat4 1 (t+t) y:ℝ)‖) = _
  rw [hMass]

theorem exists_dense_rareWeakPDETest_seq :
    ∃ seq : ℕ → RareWeakPDETest, DenseRange (fun n => (seq n).asLp) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let V := Set.range RareWeakPDETest.asLp
  letI : Nonempty V := by
    obtain ⟨p,_⟩ := Metric.denseRange_iff.mp denseRange_rareWeakPDETest_asLp 0 1 zero_lt_one
    exact ⟨⟨p.asLp,p,rfl⟩⟩
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq V
  choose f hf using fun n => (z n).property
  refine ⟨f,Metric.denseRange_iff.mpr fun x ε hε => ?_⟩
  obtain ⟨p,hp⟩ := Metric.denseRange_iff.mp denseRange_rareWeakPDETest_asLp x (ε/2) (half_pos hε)
  let y : V := ⟨p.asLp,p,rfl⟩
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hz y (ε/2) (half_pos hε)
  refine ⟨n,(dist_triangle x (y : EuclideanRealL2) ((f n).asLp)).trans_lt ?_⟩
  rw [hf n]
  exact (add_lt_add hp hn).trans_eq (by ring)

end FixedMass
