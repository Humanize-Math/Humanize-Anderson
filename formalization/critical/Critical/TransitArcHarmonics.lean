import Critical.MeterScalar
import Critical.FastRows
import Critical.ClockDiagonalMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcHarmonicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open LinearFlow
namespace Shot
variable (p : s.Shot y)
local notation "θ₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum θ₀ 0
local notation "e" => torusOperatorMode 1

/- Measure the strip on the identity matrix used by the endpoint sensors. -/
open Classical in
def harmonic (k : Grid 4) (w : Input) (z : ℕ → Ω) :=
  if h : s.Room w then Meter.diagonal (e k) (α₀ k) ((h.contact p.bound p.arc).fixedG z)
  else 0

theorem harmonic_eq (k : Grid 4) (h : s.Room w) (z : ℕ → Ω) :
    p.harmonic k w z = Meter.diagonal (e k) (α₀ k) ((h.contact p.bound p.arc).fixedG z) := by
  rw [harmonic,dif_pos h]

theorem harmonic_meas (k : Grid 4) (w : Input) : Measurable (p.harmonic k w) := by
  by_cases h : s.Room w
  · rw [funext (p.harmonic_eq k h)]
    have hm := (h.contact p.bound p.arc).fixed_measurable h.near q.short
    exact (measurable_const.mul (Complex.continuous_re.measurable.comp
      ((innerSL ℂ (e k)).measurable.comp (hm.apply_continuousLinearMap (e k))))).sub measurable_const
  have he : p.harmonic k w = fun _ => 0 := by
    funext z
    rw [harmonic,dif_neg h]
  rw [he]
  exact measurable_const

theorem harmonic_bound (k : Grid 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Input, ∀ z, |p.harmonic k w z| ≤ C := by
  have ht := div_pos (RealAxis.HeatSymbol.time_pos (-y)) (half_pos q.beta)
  refine ⟨(α₀ k)^2*(θ₀/(β/2))+|α₀ k|,by positivity,?_⟩
  intro w z
  by_cases h : s.Room w
  · rw [p.harmonic_eq k h,Meter.diagonal]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((Meter.entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans
        ((h.contact p.bound p.arc).fixed_spec h.near q.short z).2) (sq_nonneg _)
  rw [harmonic,dif_neg h,abs_zero]
  positivity

theorem harmonic_square (k : Grid 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {w u : Input}, s.Room w → s.Room u →
      (∫ z, (p.harmonic k w z - p.harmonic k u z)^2 ∂ν₀) ≤ K * dist w u ^ 2 := by
  obtain ⟨K,hK,hs⟩ := s.response_square p.bound p.arc
  let L := (α₀ k)^2
  refine ⟨L^2*K,by positivity,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  have hb (z : ℕ → Ω) : (p.harmonic k w z - p.harmonic k u z)^2 ≤ L^2*D z^2 := by
    rw [p.harmonic_eq k h,p.harmonic_eq k g,Meter.diagonal,Meter.diagonal,
      sub_sub_sub_cancel_right,← mul_sub,← Meter.entry_sub,mul_pow,← sq_abs (Meter.entry _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((Meter.entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans (hv z)) _) (sq_nonneg _)
  have hx : Integrable (fun z => (p.harmonic k w z - p.harmonic k u z)^2) ν₀ := by
    refine (hi.const_mul (L^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact (((p.harmonic_meas k w).sub (p.harmonic_meas k u)).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine (integral_mono hx (hi.const_mul (L^2)) hb).trans ?_
  rw [integral_const_mul,mul_assoc (L^2) K]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

end Shot
end Gauge
end Critical.Shield.Method.Vary
