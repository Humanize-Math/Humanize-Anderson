import Critical.TransitArcIsoLocal
import Critical.TransitArcIsoRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcIsoCellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

include hn hq hu hu' hr in
theorem iso_slot_bound (u : Cubes n) (z : ℕ → Ω) :
    |p.iso_slot h u z| ≤ (195^2*slotConst (β/2))*A^4*(a₀).S := by
  have hs := (a₀).positive
  have ht := h.shot_unit hj p.arc
  have ht' : t₀ ≤ 1 := by rw [← p.scan_time h]; exact ht
  have hv := h.iso_local hj p.arc hu hu' hr z (unitCoarseGridCentre n u) _
    (normalized_size (Real.sqrt_pos.mpr hs) hn hq u)
    (normalized_weight (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr ht) hn hq u)
  have he : |m₀| ≤ 195/(a₀).S := by
    rw [p.scan_time h]
    exact iso_symbol (Mass.pos y) ht'
  rw [p.iso_slot_apply h,abs_mul,abs_pow,abs_mul,← p.scan_time h,abs_of_pos hs]
  rw [← p.scan_time h] at he
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2)
    (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hv) hs.le)
    (by positivity) (sq_nonneg _)).trans_eq
  field_simp
  ring

include hn hq hu hr in
theorem iso_slot_difference (u : Cubes n) (z z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj p.arc) (unitCoarseGridCentre n u),
       (m.data W φ h.data.i s.grid j₀ (restore W z) a b).re =
       (m.data W φ h.data.i s.grid j₀ (restore W z') a b).re) :
    |p.iso_slot h u z - p.iso_slot h u z'| ≤ 195^2*3*U := by
  have hs := (a₀).positive
  have ht := h.shot_unit hj p.arc
  have ht' : t₀ ≤ 1 := by rw [← p.scan_time h]; exact ht
  have hv := h.iso_stable hj p.arc z hu hr (unitCoarseGridCentre n u) _
    (normalized_weight (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr ht) hn hq u) z' hh
  have he : |m₀| ≤ 195/(a₀).S := by
    rw [p.scan_time h]
    exact iso_symbol (Mass.pos y) ht'
  rw [p.iso_slot_apply h,p.iso_slot_apply h,← mul_sub,← mul_sub,← Complex.sub_re,← inner_sub_right,
    abs_mul,abs_pow,abs_mul,← p.scan_time h,abs_of_pos hs]
  rw [← p.scan_time h] at he
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2)
    (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((unit_inner _).trans hv)) hs.le)
    (by positivity) (sq_nonneg _)).trans_eq
  field_simp
  ring

end Gauge.Shot
end Critical.Shield.Method.Vary
