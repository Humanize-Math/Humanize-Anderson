import PaperAlignment.EarlierIntegral

/-! Absolute coefficient integrals and a reserve of half the spatial exponential. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


variable {L : ℝ}

def legMass (hκ : 0 < κ) := 1 + radialCost (half_pos hκ)
theorem legMass_pos (hκ : 0 < κ) : 0 < legMass hκ :=
  add_pos_of_pos_of_nonneg zero_lt_one (radialCost_nn _)

def legDensity (x : UnitTorus) (r κ : ℝ) (f : H) (y : UnitTorus) :=
  Real.exp (screeningDistanceWeight x r (κ/2) y) * ‖f y‖

theorem legDensity_int (x : UnitTorus) (r κ : ℝ) (f : H) :
    Integrable (legDensity x r κ f) μ₀ := by
  let a := screeningDistanceWeight x r (κ/2)
  exact ((Lp.memLp (Decay.weight a f)).integrable (by norm_num)).norm.congr (weight_eval a f)

theorem legDensity_bound (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hL : 0 < L) (hf : ‖Decay.weight (screeningDistanceWeight x r κ) f‖ ≤ L) :
    (∫ y, legDensity x r κ f y ∂μ₀) ≤ legMass hk * r^2 * L := by
  let a := screeningDistanceWeight x r (κ/2)
  let b := screeningDistanceWeight x r κ
  let W := Decay.weight b f
  let U := Decay.radial x r (κ/2)
  have he (y : UnitTorus) : b y + U y = a y := by
    change b y + -(a y) = a y
    simp only [a,b,screeningDistanceWeight,ContinuousMap.coe_mk]
    ring
  have hw : Integrable (fun y => ‖W y‖^2) μ₀ :=
    (Lp.memLp W).integrable_norm_pow (p:=2) (by decide)
  have hi : Integrable (fun y => Real.exp (U y)^2) μ₀ :=
    (U.continuous.rexp.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : (r^2*L)*(∫ y, legDensity x r κ f y ∂μ₀) ≤
      r^4*‖W‖^2 + L^2*mass U := by
    rw [←complexL2_integral_norm_sq,mass,←integral_const_mul,←integral_const_mul,
      ←integral_const_mul,←integral_add (hw.const_mul _) (hi.const_mul _)]
    refine integral_mono_ae ((legDensity_int _ _ _ _).const_mul _) ((hw.const_mul _).add (hi.const_mul _)) ?_
    filter_upwards [weight_eval b f] with y hy
    have h₀ : legDensity x r κ f y = ‖W y‖ * Real.exp (U y) := by
      change Real.exp (a y)*‖f y‖ = ‖Decay.weight b f y‖ * _
      rw [hy,←he y,Real.exp_add]
      ring
    rw [h₀]
    nlinarith only [sq_nonneg (r^2*‖W y‖-L*Real.exp (U y)),
      show 0 ≤ r^2*L*(‖W y‖*Real.exp (U y)) by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < r^2*L by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (show 0 ≤ r^4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (radial_mass (half_pos hk) hr hu x) (sq_nonneg L)
  refine hb.trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold legMass
  ring

def density (p : PT) (r κ : ℝ) (f g : H) (z : PT) :=
  legDensity p.1 r κ f z.1 * legDensity p.2 r κ g z.2

theorem density_int (p : PT) (r κ : ℝ) (f g : H) : Integrable (density p r κ f g) ν₂ :=
  (legDensity_int _ _ _ _).mul_prod (legDensity_int _ _ _ _)

theorem density_bound {p : PT} (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hL : 0 < L) (hf : ‖Decay.weight (screeningDistanceWeight p.1 r κ) f‖ ≤ L)
    (hg : ‖Decay.weight (screeningDistanceWeight p.2 r κ) g‖ ≤ L) :
    (∫ z, density p r κ f g z ∂ν₂) ≤ (legMass hk*r^2*L)^2 := by
  unfold density
  rw [integral_prod_mul,sq (legMass hk*r^2*L)]
  have hh := legMass_pos hk
  exact mul_le_mul (legDensity_bound hr hu hk hL hf) (legDensity_bound hr hu hk hL hg)
    (integral_nonneg (fun _ => by unfold legDensity; positivity)) (by positivity)

#print axioms density_bound
end Gauge.Board
end Critical.Shield.Method.Vary