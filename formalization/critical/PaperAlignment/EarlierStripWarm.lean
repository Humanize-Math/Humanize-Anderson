import PaperAlignment.EarlierStripScale
import PaperAlignment.EarlierFocusedCenter

/-! Exact deterministic integral representation of the old-width report by shorter heat tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripWarmUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripWarmVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

def stripWarmD (hκ : 0 < κ) (b : ℝ) :=
  (stripPulse hκ/(b/2)*(stripPulse hκ/(b/2)))^2

theorem strip_warm_nn (hκ : 0 < κ) (b : ℝ) : 0 ≤ stripWarmD hκ b :=
  sq_nonneg _

theorem strip_warm_exact (hκ : 0 < κ) (hb : 0 < b) (hu : b ≤ 1)
    (hδ : 0 < δ) (hd : δ ≤ 1/32) (p : PT) :
    ∃ K : PT → ℂ, StripKernel p (Real.sqrt (b/2)) κ (stripWarmD hκ b) K ∧
      ∀ T : Op, Reading.report hb T p = ∫ u, K u * Reading.shortReport hb hδ T u ∂ν₂ := by
  let w := Real.sqrt (b/2)
  let t := (b/16-δ*b)/2
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have he : w^2 = b/2 := Real.sq_sqrt (by positivity)
  have hu' : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hu]⟩
  have hl : w^2/32 ≤ t := by
    rw [he];unfold t;linarith only [mul_le_mul_of_nonneg_right hd hb.le]
  have hh : t ≤ w^2/16 := by
    rw [he];unfold t;linarith only [mul_pos hδ hb]
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0 < w^2/32) hl
  have hp := strip_pulse_input hκ hw hu' ht hl hh
  obtain ⟨K,hK,heq⟩ := strip_coeff_kernel (p:=p) hκ hw le_rfl hu' ht hl hh (hp p.1) (hp p.2)
  rw [he] at hK
  refine ⟨K,hK,?_⟩
  intro T
  have HS (a : UnitTorus) : torusFourierHeat (δ*b) (mul_pos hδ hb).le
      (torusFourierHeat (L:=1) t ht.le (physicalHeatVector ht a)) =
      physicalHeatVector (Shot.warm_pos hb) a := by
    rw [physicalHeatVector_add ht ht,physicalHeatVector_add (mul_pos hδ hb) (add_pos ht ht)]
    congr 1
    unfold t
    ring
  have h := coeff_kernel (mul_pos hδ hb) T
    (torusFourierHeat (L:=1) t ht.le (physicalHeatVector ht p.1))
    (torusFourierHeat (L:=1) t ht.le (physicalHeatVector ht p.2))
  dsimp only at h
  rw [HS,HS] at h
  unfold Reading.report Reading.shortReport
  rw [physicalHeatSmoothedKernel, h, ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [heq] with u hu
  rw [hu]
  ring

theorem strip_warm_shift (hκ : 0 < κ) (hw : 0 < w) (hr : w ≤ r)
    (hD : 0 ≤ D) (p q u : PT) :
    stripEnvelope q r κ 1 p * stripEnvelope p w (2*κ) D u ≤ stripEnvelope q r κ D u := by
  have hr' := hw.trans_le hr
  unfold stripEnvelope
  rw [one_mul,mul_left_comm _ D,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
  have hm := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ dist u.1 p.1 + dist u.2 p.2) hw hr
  have he := div_le_div_of_nonneg_right (add_le_add
    (dist_triangle u.1 p.1 q.1) (dist_triangle u.2 p.2 q.2)) hr'.le
  rw [show dist u.1 p.1 + dist p.1 q.1 + (dist u.2 p.2 + dist p.2 q.2) =
    (dist u.1 p.1 + dist u.2 p.2) + (dist p.1 q.1 + dist p.2 q.2) by ring,
    add_div (dist u.1 p.1 + dist u.2 p.2)] at he
  linarith only [mul_le_mul_of_nonneg_left he hκ.le,mul_le_mul_of_nonneg_left hm hκ.le,
    mul_nonneg hκ.le (by positivity : 0 ≤ (dist u.1 p.1 + dist u.2 p.2)/w)]

end Gauge.Board
end Critical.Shield.Method.Vary
end
