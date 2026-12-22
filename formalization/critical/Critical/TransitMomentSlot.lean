import Critical.TransitMomentLocal
import Critical.AnnulusMode

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentSlotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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
local notation "m₀" => refSum (radiusTime y) (kinetic (Prod.fst (Prod.snd w))) (0:Grid 4)
variable {n : ℕ}

def slot (u : Cubes n) (z : ℕ → Ω) :=
  m₀^2 * (⟪unitVector,(a₀).G z (probe u)⟫_ℂ).re

theorem slot_measurable (u : Cubes n) : Measurable (p.slot h u) := by
  have hb : StronglyMeasurable (a₀).b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  have hg := green_meas (a₀) hb
  exact (show Continuous (fun X : UnitTorusOperator =>
    m₀^2 * (⟪unitVector,X (probe u)⟫_ℂ).re) by fun_prop).measurable.comp hg.measurable

theorem slot_sum (hn : 0 < n) (z : ℕ → Ω) :
    p.observedMode 0 w z = (∑ u : Cubes n, p.slot h u z) - m₀ := by
  rw [p.mode_read h]
  change m₀^2 * obs 0 (reaction (a₀).b t₀ (kinetic w.2.1) z) - m₀ = _
  rw [p.reaction_eq h]
  simp only [slot,← Finset.mul_sum,← Complex.re_sum,← inner_sum,← map_sum,probe_sum hn]
  rfl

theorem slot_center (hn : 0 < n) {H : ℝ} (hb : ∀ (u : Cubes n) (z), |p.slot h u z| ≤ H)
    (z : ℕ → Ω) :
    p.centeredProbe w z =
      ∑ u : Cubes n, (p.slot h u z - ∫ b, p.slot h u b ∂ν₀) := by
  have hi (u : Cubes n) : Integrable (p.slot h u) ν₀ :=
    (integrable_const H).mono' (p.slot_measurable h u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb u x))
  have hs : Integrable (fun z => ∑ u : Cubes n, p.slot h u z) ν₀ :=
    integrable_finset_sum _ (fun u _ => hi u)
  rw [centeredProbe,show p.observedMode 0 w =
    fun z => (∑ u : Cubes n, p.slot h u z) - m₀ from funext (p.slot_sum h hn)]
  rw [integral_sub hs (integrable_const _),integral_finset_sum _ (fun u _ => hi u),
    integral_const,Finset.sum_sub_distrib]
  simp

theorem slot_apply (u : Cubes n) (z : ℕ → Ω) :
    p.slot h u z = m₀^2 * (t₀*(⟪unitVector,(a₀).G z
      (Strip.normalized (Real.sqrt t₀) u)⟫_ℂ).re) := by
  have hp := Mass.pos y
  have he : probe u = t₀ • Strip.normalized (Real.sqrt t₀) u := by
    rw [Strip.normalized,Real.sq_sqrt hp.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [slot,he,← Complex.coe_smul,map_smul,inner_smul_right,Complex.re_ofReal_mul]

end Gauge.Shot
end Critical.Shield.Method.Vary
