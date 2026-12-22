import PaperAlignment.EarlierStripWarmBound

/-! The positive envelope for one insertion probe has a scale-free polynomial mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripWarmMassUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripWarmMassVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

variable {A χ V : ℝ}

def stripWarmFactor (hκ : 0 < κ) (L V : ℝ) :=
  (Real.exp κ * L)^2 * V * radialCost (half_pos hκ) * (2*stripPulse hκ)^4

def stripWarmSize (hκ : 0 < κ) (b r L V A χ : ℝ) :=
  stripWarmFactor hκ L V * A^6 * (r^2/b)^9 * χ^12

def stripWarmKernel (hκ : 0 < κ) (b r L V A χ : ℝ) (q : PT) :=
  stripEnvelope q (χ*r) κ (stripWarmSize hκ b r L V A χ/(χ*r)^8)

theorem strip_warm_factor_nn (hκ : 0 < κ) (L : ℝ) (hV : 0 ≤ V) :
    0 ≤ stripWarmFactor hκ L V := by
  have := radialCost_nn (half_pos hκ)
  unfold stripWarmFactor
  positivity

theorem strip_warm_mass (hκ : 0 < κ) (hb : 0 < b) (hr : 0 < r)
    (hχ : 0 < χ) (hV : 0 ≤ V) (q : PT) (L A : ℝ) :
    Integrable (stripWarmKernel hκ b r L V A χ q) ν₂ ∧
    (∀ u, 0 ≤ stripWarmKernel hκ b r L V A χ q u) ∧
    (∫ u, stripWarmKernel hκ b r L V A χ q u ∂ν₂) ≤
      stripWarmSize hκ b r L V A χ * (radialCost (show 0 < κ/4 by positivity))^2 := by
  have hD : 0 ≤ stripWarmSize hκ b r L V A χ := by
    have := strip_warm_factor_nn hκ L hV
    unfold stripWarmSize
    positivity
  exact ⟨strip_envelope_int _ _ _ _,fun _ => by unfold stripWarmKernel stripEnvelope;positivity,
    strip_mass hD (mul_pos hχ hr) hκ q⟩

theorem strip_warm_size_bound (hκ : 0 < κ) {n : ℕ} (hA : 1 ≤ A)
    (hb : 0 < b) (hV : 0 ≤ V) (hχ : 0 ≤ χ) (hs : χ ≤ A^3)
    (hh : r^2/b ≤ A^n) (L : ℝ) :
    stripWarmSize hκ b r L V A χ ≤ stripWarmFactor hκ L V * A^(n*9+42) := by
  have h₁ := strip_warm_factor_nn hκ L hV
  have h₂ : 0 ≤ A := zero_le_one.trans hA
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 9)
    (by positivity : 0 ≤ stripWarmFactor hκ L V*A^6)) (pow_le_pow_left₀ hχ hs 12) (by positivity)
    (by positivity)).trans_eq ?_
  rw [pow_add,pow_mul A n 9]
  ring

theorem strip_warm_paid (hκ : 0 < κ) (hb : 0 < b) (hu : b ≤ 1) (hr : 0 < r)
    (hχ : 0 < χ) (hw : Real.sqrt (b/2) ≤ χ*r)
    (hδ : 0 < δ) (hd : δ ≤ 1/32) (T : Op) (hσ : 0 < σ)
    (hV : 0 ≤ V) (q : PT) (L A : ℝ) :
    σ * (pulsePrice (r^2) b (L*A^2) A κ * (V *
      tapered ν₂ (earlierPairFee q (χ*r) κ) (fun u => ‖Reading.report hb T u‖/σ))) ≤
      ∫ u, stripWarmKernel hκ b r L V A χ q u * ‖Reading.shortReport hb hδ T u‖ ∂ν₂ := by
  let c := pulsePrice (r^2) b (L*A^2) A κ
  let d := radialCost (half_pos hκ)*(χ*r)^4
  have hc : 0 ≤ c := by unfold c pulsePrice;positivity
  have he (u : PT) : stripWarmKernel hκ b r L V A χ q u =
      c * (V * (d * stripEnvelope q (χ*r) κ (stripWarmD hκ b) u)) := by
    unfold c pulsePrice d stripWarmKernel stripWarmSize stripWarmFactor stripWarmD stripEnvelope
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (strip_rms_fill hκ hb hu hw hδ hd T hσ q) hV) hc) hσ.le).trans_eq ?_
  have h : (∫ u, stripWarmKernel hκ b r L V A χ q u * ‖Reading.shortReport hb hδ T u‖ ∂ν₂) =
      c * (V * (d * stripWarmFill hb hδ hκ T q (χ*r))) := by
    unfold stripWarmFill
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [he]
    ring
  rw [h]
  change σ * (c * (V * (d * (stripWarmFill hb hδ hκ T q (χ*r)/σ)))) = _
  field_simp

end Gauge.Board
end Critical.Shield.Method.Vary
end
