import Critical.TransitArcOutputDual
import Critical.TransitArcResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcProjectedGreenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}

local notation "r₀" => Real.sqrt (Contact.S (h.contact p.bound p.arc))

variable (hj : s.grid.firstFace y < s.grid.k) {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ (h.contact p.bound p.arc).S)
    (hr : s.IsoRitz h hj p.arc U) (hn : 0 < n) (hq : 1/(n:ℝ) ≤ Real.sqrt (h.contact p.bound p.arc).S)


def fixedColumn (k : Grid 4) (z : ℕ → Ω) :=
  Meter.marked (torusOperatorMode 1 k) (refSum (radiusTime y) 0 k) ((a₀).fixedG z)

theorem fixedColumn_meas (k : Grid 4) : Measurable (p.fixedColumn h k) :=
  measurable_const.smul (((a₀).fixed_measurable h.near q.short).apply_continuousLinearMap _)

theorem fixedColumn_zero (z : ℕ → Ω) :
    p.fixedColumn h 0 z = (m₀:ℂ) • (a₀).fixedG z unitVector := rfl

include hn hq hu hu' hr in
theorem output_bound (u : Cubes n) (z : ℕ → Ω) :
    ‖output u (p.fixedColumn h 0 z)‖ ≤ 195*(slotConst (β/2)*A^4*(a₀).S) := by
  have hs := (a₀).positive
  have ht := h.shot_unit hj p.arc
  have hp := slotConst_pos (half_pos q.beta)
  have he : |m₀| ≤ 195/(a₀).S := by
    rw [p.scan_time h]
    exact iso_symbol (Mass.pos y) (by rw [← p.scan_time h]; exact ht)
  refine output_dual u (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr ht) hn hq _
    (by positivity) ?_
  intro f hf hw
  rw [p.fixedColumn_zero h,inner_smul_left,p.harmonic_symmetric h z,
    norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul he (h.iso_local hj p.arc hu hu' hr z _ f hf hw)
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

include hn hq hu hr in
theorem output_difference (u : Cubes n) (z z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj p.arc) (unitCoarseGridCentre n u),
       (m.data W φ h.data.i s.grid j₀ (restore W z) a b).re =
       (m.data W φ h.data.i s.grid j₀ (restore W z') a b).re) :
    ‖output u (p.fixedColumn h 0 z) - output u (p.fixedColumn h 0 z')‖ ≤ 195*(3*U) := by
  have hs := (a₀).positive
  have ht := h.shot_unit hj p.arc
  have he : |m₀| ≤ 195/(a₀).S := by
    rw [p.scan_time h]
    exact iso_symbol (Mass.pos y) (by rw [← p.scan_time h]; exact ht)
  rw [← output_sub]
  refine output_dual u (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr ht) hn hq _
    (by positivity) ?_
  intro f _ hw
  rw [p.fixedColumn_zero h,p.fixedColumn_zero h,← smul_sub,inner_smul_left,inner_sub_left,
    p.harmonic_symmetric h z,p.harmonic_symmetric h z',← inner_sub_right,
    norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul he ((unit_inner _).trans (h.iso_stable hj p.arc z hu hr _ f hw z' hh))
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

end Gauge.Shot
end Critical.Shield.Method.Vary
