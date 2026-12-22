import Critical.TangentStartTail
import PaperAlignment.EarlierPanelLeg
import PaperAlignment.EarlierPanelMass
import PaperAlignment.EarlierReport

/-! A positive amount of unspent heat converts the weighted L² control of a stripped input to a deterministic pointwise envelope. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripLegUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripLegVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

def stripPulse (hκ : 0 < κ) := (exists_norm_weighted_restricted_physicalHeatVector_le_interval
  (β:=1) (by norm_num : (0:ℝ) < 1/32) hκ.le).choose

theorem stripPulse_nn (hκ : 0 < κ) : 0 ≤ stripPulse hκ :=
  (exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β:=1) (by norm_num : (0:ℝ) < 1/32) hκ.le).choose_spec.1

theorem strip_pulse_input (hκ : 0 < κ) (hw : 0 < w) (hu : w ≤ 1) (ht : 0 < t)
    (hl : w^2/32 ≤ t) (hh : t ≤ w^2/16) (y : UnitTorus) :
    ‖Decay.weight (screeningDistanceWeight y w κ) (physicalHeatVector (L:=1) ht y)‖ ≤
      stripPulse hκ / w^2 := by
  have he := (exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β:=1) (by norm_num : (0:ℝ) < 1/32) hκ.le).choose_spec.2 hw ht hu
    (by linarith only [hh,pow_le_one₀ hw.le hu (n:=2)]) (by linarith only [hl])
    (by linarith only [hh,sq_nonneg w]) y Set.univ MeasurableSet.univ
  have hu' (f : H) : restrictedTorusL2 Set.univ MeasurableSet.univ f = f := by
    apply Lp.ext
    have hc : ⇑(restrictedTorusL2 Set.univ MeasurableSet.univ f) =ᵐ[μ₀] Set.univ.indicator f :=
      MemLp.coeFn_toLp _
    simpa using hc
  rw [hu', inv_pow,←div_eq_mul_inv] at he
  exact he

theorem strip_pulse_triangle (hκ : 0 < κ) (hw : 0 < w) (hr : w ≤ r) (hu : r ≤ 1)
    (x y z : UnitTorus) :
    (-(screeningDistanceWeight x r κ)) z ≤
      taperLeg x r κ y + screeningDistanceWeight y w κ z := by
  have hr' := hw.trans_le hr
  have h₁ := (screeningDistanceWeight_bounds x z hr' hu hκ.le).1
  have h₂ := (screeningDistanceWeight_bounds y z hw (hr.trans hu) hκ.le).1
  have h₃ := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hκ.le hw hr)
    (by positivity : 0 ≤ 2*dist z y/3)).trans h₂
  have h₄ := dist_triangle y z x
  rw [dist_comm y z] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ κ/r)
  change -screeningDistanceWeight x r κ z ≤
    -(κ/r)*(2*dist y x/3) + screeningDistanceWeight y w κ z
  linarith only [h₁,h₃,h₅]

theorem strip_leg_decay (hκ : 0 < κ) (hw : 0 < w) (hr : w ≤ r) (hu : r ≤ 1)
    (ht : 0 < t) (hl : w^2/32 ≤ t) (hh : t ≤ w^2/16)
    (hf : ‖Decay.weight (screeningDistanceWeight x r κ) f‖ ≤ L) :
    ∀ᵐ y ∂μ₀, ‖torusFourierHeat (L:=1) t ht.le f y‖ ≤
      Real.exp (taperLeg x r κ y)*(stripPulse hκ/w^2*L) := by
  let ψ := screeningDistanceWeight x r κ
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht f] with y hy
  let V := physicalHeatVector (L:=1) ht y
  have h₁ := (Trajectory.FirstContact.Outer.Start.weight_mono (-ψ) (screeningDistanceWeight y w κ)
    V (taperLeg x r κ y) (strip_pulse_triangle hκ hw hr hu x y)).trans
    (mul_le_mul_of_nonneg_left (strip_pulse_input hκ hw (hr.trans hu) ht hl hh y) (Real.exp_pos _).le)
  have he : ⟪V,f⟫_ℂ = ⟪Decay.weight (-ψ) V,Decay.weight ψ f⟫_ℂ := by
    rw [←Decay.weight_sym,weight_cancel]
  rw [hy,he,←mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul h₁ hf (norm_nonneg _) ((norm_nonneg _).trans h₁))

end Gauge.Board
end Critical.Shield.Method.Vary
end
