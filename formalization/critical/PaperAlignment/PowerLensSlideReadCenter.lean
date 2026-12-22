import PaperAlignment.PowerLensSlideReadNorm
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter Set
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensSlideContactCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}

def probeCenter (μ : Measure Ω) (V : Ω → UnitTorusOperator) (z : Ω) :=
  V z - ∫ b, V b ∂μ

omit [HeatRatio] [IsProbabilityMeasure μ] in
theorem probeCenter_eq (hi : Integrable V μ) (u v : UnitTorusL2) (c : ℂ) (z : Ω) :
    c * ⟪u,probeCenter μ V z v⟫_ℂ =
    c * ⟪u,V z v⟫_ℂ - ∫ b, c * ⟪u,V b v⟫_ℂ ∂μ := by
  have he : Integrable (fun b => V b v) μ :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 v).integrable_comp hi
  rw [probeCenter,ContinuousLinearMap.sub_apply,ContinuousLinearMap.integral_apply hi,
    inner_sub_right,←integral_inner he,mul_sub,integral_const_mul]

theorem inverseProbe_center {D r : ℝ} (hd : ProbePrice D)
    (hr : 0 < r) (hu : r ≤ 1) (hπ : 2*Real.pi*r ≤ 1)
    (hs : a.S = r^2) (hG : matrixCube G (1/8)) (ha : a.a = matrixHeat G hG)
    {k : ℕ} (hk : 4 ≤ k)
    (hV : Integrable V μ)
    (hb : ∀ q : Pair, Bound μ k (fun z =>
      Reading.shortReport a.positive (half_pos heatRatio_pos) (V z) q -
      ∫ b, Reading.shortReport a.positive (half_pos heatRatio_pos) (V b) q ∂μ) L) (q : Pair) :
    Bound μ k (fun z => a.inversePoint (((a.base^2:ℝ):ℂ) • V z) q -
      ∫ b, a.inversePoint (((a.base^2:ℝ):ℂ) • V b) q ∂μ) (D^2*L) := by
  have hm : AEStronglyMeasurable (probeCenter μ V) μ :=
    hV.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hn (p : Pair) : Bound μ k (fun z =>
      Reading.shortReport a.positive (half_pos heatRatio_pos) (probeCenter μ V z) p) L := by
    simp only [Reading.shortReport,physicalHeatSmoothedKernel,probeCenter_eq hV]
    exact hb p
  have hh := a.inverseProbe_bound hd hr hu hπ hs hG ha hk hm hn q
  simp only [a.inverseProbe_pair,probeCenter_eq hV] at hh ⊢
  exact hh

end Critical.Trajectory.FirstContact.Contact
end

