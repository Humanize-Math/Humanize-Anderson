import PaperAlignment.EarlierStripWarm

/-! Linear deterministic envelope for the old boundary RMS, with explicit dependence on the heat scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripWarmBoundUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierStripWarmBoundVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

attribute [local fun_prop] continuous_physicalHeatVector

def stripWarmFill (hb : 0 < b) (hδ : 0 < δ) (hκ : 0 < κ) (T : Op) (q : PT) (r : ℝ) :=
  ∫ u, stripEnvelope q r κ (stripWarmD hκ b) u * ‖Reading.shortReport hb hδ T u‖ ∂ν₂

theorem strip_warm_fill_nn (hb : 0 < b) (hδ : 0 < δ) (hκ : 0 < κ) (T : Op) (q : PT) (r : ℝ) :
    0 ≤ stripWarmFill hb hδ hκ T q r := by
  apply integral_nonneg
  intro u
  unfold stripEnvelope stripWarmD
  positivity

theorem strip_warm_transfer (hκ : 0 < κ) (hb : 0 < b) (hu : b ≤ 1) (hr : Real.sqrt (b/2) ≤ r)
    (hδ : 0 < δ) (hd : δ ≤ 1/32) (T : Op) (q p : PT) :
    stripEnvelope q r κ 1 p * ‖Reading.report hb T p‖ ≤ stripWarmFill hb hδ hκ T q r := by
  obtain ⟨K,hK,heq⟩ := strip_warm_exact hκ hb hu hδ hd p
  let G := fun u => stripEnvelope q r κ (stripWarmD hκ b) u * ‖Reading.shortReport hb hδ T u‖
  have hc : Continuous G := by unfold G stripEnvelope Reading.shortReport physicalHeatSmoothedKernel;fun_prop
  have hi : Integrable G ν₂ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := stripEnvelope q r κ 1 p
  have hn : 0 ≤ c := by unfold c stripEnvelope;positivity
  change c * ‖Reading.report hb T p‖ ≤ _
  rw [heq T, ←Real.norm_of_nonneg hn, ←Complex.norm_real, ←norm_mul, ←integral_const_mul]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with u
  unfold G
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn,norm_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hK.2 u) hn).trans
    (strip_warm_shift hκ (Real.sqrt_pos.mpr (by positivity)) hr (strip_warm_nn _ _) p q u)) (norm_nonneg _)

theorem strip_rms_fill (hκ : 0 < κ) (hb : 0 < b) (hu : b ≤ 1) (hr : Real.sqrt (b/2) ≤ r)
    (hδ : 0 < δ) (hd : δ ≤ 1/32) (T : Op) (hσ : 0 < σ) (q : PT) :
    tapered ν₂ (earlierPairFee q r κ) (fun u => ‖Reading.report hb T u‖/σ) ≤
      radialCost (show 0 < κ/2 by positivity)*r^4 * (stripWarmFill hb hδ hκ T q r / σ) := by
  let Z := stripWarmFill hb hδ hκ T q r / σ
  have hn : 0 ≤ Z := div_nonneg (strip_warm_fill_nn _ _ _ _ _ _) hσ.le
  let E := earlierPairFee q r (κ/2)
  let F (u : PT) := earlierPairFee q r κ u * ‖‖Reading.report hb T u‖/σ‖^2
  have hf : Continuous F := by unfold F earlierPairFee Reading.report physicalHeatSmoothedKernel;fun_prop
  have he : Continuous E := by unfold E earlierPairFee;fun_prop
  have hi : Integrable F ν₂ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable E ν₂ := he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : ∀ u, F u ≤ E u * Z^2 := by
    intro u
    have hc : stripEnvelope q r κ 1 u * ‖‖Reading.report hb T u‖/σ‖ ≤ Z := by
      rw [Real.norm_of_nonneg (by positivity),←mul_div_assoc]
      exact div_le_div_of_nonneg_right (strip_warm_transfer hκ hb hu hr hδ hd T q u) hσ.le
    have hh : earlierPairFee q r κ u = E u * (stripEnvelope q r κ 1 u)^2 := by
      unfold E earlierPairFee stripEnvelope taperLeg
      simp only [ContinuousMap.coe_mk,one_mul,sq,←Real.exp_add]
      congr 1
      ring
    unfold F
    rw [hh,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold stripEnvelope;positivity) hc 2)
      (by unfold E earlierPairFee;positivity)
  have h₂ := integral_mono hi (hj.mul_const (Z^2)) h₁
  rw [integral_mul_const] at h₂
  have h₃ : 0 < r := (Real.sqrt_pos.mpr (by positivity : 0 < b/2)).trans_le hr
  refine (Real.sqrt_le_sqrt h₂).trans ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq hn]
  exact mul_le_mul_of_nonneg_right (earlier_pair_volume (show 0 < κ/2 by positivity) h₃ q) hn

end Gauge.Board
end Critical.Shield.Method.Vary
end
