import PaperAlignment.PowerLensSlideReadTail
import PaperAlignment.PowerLensSlideReadSplit
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter Set
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensSlideContactVolumeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}

open Shield Shield.Alarm
def ProbePrice (D : ℝ) : Prop :=
  ∀ {Z : Type} [MeasurableSpace Z] {β : ℝ} (b : Contact Z β) {r : ℝ},
    0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → b.S = r^2 →
    ∀ {Q : KineticMatrix} (hQ : matrixCube Q (1/8)), b.a = matrixHeat Q hQ →
    ∀ x : UnitTorus, volumeCost (b.inverseProbe x) ≤ D

theorem inverseProbe_volume : ∃ D : ℝ, 1 ≤ D ∧ ProbePrice D := by
  let σ := heatRatio/2
  obtain ⟨C,γ,hc,hγ,h⟩ := diagonal_tail (half_pos heatRatio_pos) σ
  refine ⟨max 1 (C*packing γ),le_max_left _ _,?_⟩
  intro Z _ β b r hr hu hπ hs Q hQ ha x
  have ht : 4*(b.S*heatRatio/2) ≤ 1 := by
    rw [hs]
    nlinarith only [pow_le_one₀ hr.le hu (n:=2),heatRatio_pos,heatRatio_le]
  have hw : heatRatio/2*r^2 = b.S*heatRatio/2 := by rw [hs]; ring
  have h₁ := (h hr hu hπ b.half_ratio_pos hw.le hw.ge ht hQ x).2
  have h₂ : volumeCost (b.inverseHalf x) ≤ r^2*(C*r⁻¹^4)*packing γ := by
    rw [b.inverseHalf_eq ha hs]
    exact beam_integral_price hr (by positivity) hγ h₁
  have hb : b.base ≤ r^2 := by
    rw [← hs,b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  rw [inverseProbe,volumeCost_smul,Complex.norm_real,Real.norm_of_nonneg b.base_pos.le]
  refine le_trans (mul_le_mul hb h₂ (volumeCost_pos _) (sq_nonneg _))
    (le_trans (le_of_eq ?_) (le_max_right _ _))
  field_simp
  <;> ring

end Critical.Trajectory.FirstContact.Contact
end

