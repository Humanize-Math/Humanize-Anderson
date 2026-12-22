import PaperAlignment.EarlierPanelMass
import Critical.AnnulusBallSquare

/-! The two endpoints may have distinct centers. Their exponential weight costs only the volume of a pair of physical cells. -/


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


local instance earlierPanelRMSVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent.Even Tangent.Even.Pieces

theorem earlier_weighted_rms {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    {p : ℕ} (hp : p ≠ 0) {w : Γ → ℝ} (hw : ∀ t, 0 ≤ w t) (hm : Measurable w)
    (hi : Integrable w ρ) {Y : Γ → Ω → ℝ} (hy : Measurable (Function.uncurry Y))
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ u, Bound μ (2*p) (Y u) a) :
    Bound μ (2*p) (fun z => tapered ρ w (fun t => Y t z)) (Real.sqrt (∫ t, w t ∂ρ) * a) := by
  let π := ρ.withDensity (fun t => ENNReal.ofReal (w t))
  letI : IsFiniteMeasure π := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have he : π.real univ = ∫ t, w t ∂ρ := by
    unfold Measure.real π
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hw) hm.aestronglyMeasurable]
  have hu (z : Ω) : tapered ρ w (fun t => Y t z) =
      Real.sqrt (∫ t, ‖Y t z‖^2 ∂π) := by
    unfold tapered π
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  simp_rw [hu,←he]
  exact Bound.rms (F:=fun z : Ω × Γ => Y z.2 z.1) (ρ:=π) hp ha
    (hy.comp measurable_swap).aestronglyMeasurable hb

theorem earlier_pair_rms {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : PT → Ω → ℝ} (hy : Measurable (Function.uncurry Y)) {a : ℝ}
    (hb : ∀ u, Bound μ 128 (Y u) a)
    (p : PT) (hr : 0 < r) (hk : 0 < κ) :
    Bound μ 128 (fun z => tapered ν₂ (earlierPairFee p r κ) (fun t => Y t z))
      (radialCost hk*r^4*a) := by
  have h : Continuous (earlierPairFee p r κ) := by
    unfold earlierPairFee
    fun_prop
  have ha := (hb (0,0)).pos
  refine (earlier_weighted_rms (p:=64) (w:=earlierPairFee p r κ)
    (by decide) (fun _ => by unfold earlierPairFee; positivity) h.measurable
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hy ha hb).mono (mul_le_mul_of_nonneg_right (earlier_pair_volume hk hr p) ha)

end Gauge.Board
end Critical.Shield.Method.Vary