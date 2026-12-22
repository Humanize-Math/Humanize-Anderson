import Critical.TransitMomentSlot
import Critical.TransitArcVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMomentSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}

def iso_slot (u : Cubes n) (z : ℕ → Ω) :=
  m₀^2 * (⟪unitVector,(a₀).fixedG z (probe u)⟫_ℂ).re

theorem iso_slot_measurable (u : Cubes n) : Measurable (p.iso_slot h u) := by
  have hg := (a₀).fixed_measurable h.near q.short
  have hm := Complex.continuous_re.measurable.comp
    ((innerSL ℂ unitVector).measurable.comp (hg.apply_continuousLinearMap (probe u)))
  exact measurable_const.mul hm

theorem iso_slot_sum (hn : 0 < n) (z : ℕ → Ω) :
    p.harmonic 0 w z = (∑ u : Cubes n, p.iso_slot h u z) - m₀ := by
  have ht : RealAxis.HeatSymbol.time (-y) = t₀ := p.scan_time h
  rw [p.harmonic_eq _ h,ht,Meter.diagonal,Meter.entry]
  simp only [iso_slot,← Finset.mul_sum,← Complex.re_sum,← inner_sum,← map_sum,probe_sum hn]

theorem iso_slot_center (hn : 0 < n) {H : ℝ} (hb : ∀ (u : Cubes n) (z), |p.iso_slot h u z| ≤ H)
    (z : ℕ → Ω) :
    p.harmonicFluctuation w z =
      ∑ u : Cubes n, (p.iso_slot h u z - ∫ b, p.iso_slot h u b ∂ν₀) := by
  have hi (u : Cubes n) : Integrable (p.iso_slot h u) ν₀ :=
    (integrable_const H).mono' (p.iso_slot_measurable h u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb u x))
  have hs : Integrable (fun z => ∑ u : Cubes n, p.iso_slot h u z) ν₀ :=
    integrable_finset_sum _ (fun u _ => hi u)
  rw [harmonicFluctuation,show p.harmonic 0 w =
    fun z => (∑ u : Cubes n, p.iso_slot h u z) - m₀ from funext (p.iso_slot_sum h hn)]
  rw [integral_sub hs (integrable_const _),integral_finset_sum _ (fun u _ => hi u),
    integral_const,Finset.sum_sub_distrib]
  simp

theorem iso_slot_apply (u : Cubes n) (z : ℕ → Ω) :
    p.iso_slot h u z = m₀^2 * (t₀*(⟪unitVector,(a₀).fixedG z
      (Strip.normalized (Real.sqrt t₀) u)⟫_ℂ).re) := by
  have hp := Mass.pos y
  have he : probe u = t₀ • Strip.normalized (Real.sqrt t₀) u := by
    rw [Strip.normalized,Real.sq_sqrt hp.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [iso_slot,he,← Complex.coe_smul,map_smul,inner_smul_right,Complex.re_ofReal_mul]

end Gauge.Shot
end Critical.Shield.Method.Vary
