import Critical.TransitArcIsoSlot
import Critical.SpatialTop

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMomentRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000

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


theorem iso_symbol {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    |refSum t 0 0| ≤ 195/t := by
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  have he : refSymbol 0 0 = 1 := by
    simp [refSymbol,matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  have h₁ := correctionSymbol_le_inv_time ht (refSymbol_pos hx 0)
  rw [← one_div] at h₁
  rw [abs_of_pos (refSum_pos ht hx _),refSum,refShift]
  refine (add_le_add he.le h₁).trans ?_
  conv_lhs => lhs; rw [← div_self ht.ne']
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hu]) ht.le

include h in
theorem iso_range (ht : t₀ ≤ 1) (z : ℕ → Ω) :
    |p.harmonic 0 w z| ≤ (195^2/(β/2)+195)/t₀ := by
  have hu : ‖(a₀).fixedG z‖ ≤ t₀/(β/2) := by
    rw [← p.scan_time h]
    exact ((a₀).fixed_spec h.near q.short z).2
  have he := Mass.pos y
  have hv := iso_symbol he ht
  have hs : RealAxis.HeatSymbol.time (-y) = t₀ := p.scan_time h
  rw [p.harmonic_eq _ h,hs]
  change |m₀^2 * obs 0 ((a₀).fixedG z) - m₀| ≤ _
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_pow]
  exact (add_le_add (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv _)
    ((obs_cost _ _).trans hu) (abs_nonneg _) (sq_nonneg _)) hv).trans_eq
    (by have hb := q.beta; field_simp; ring)

include h in
theorem iso_center_range (ht : t₀ ≤ 1) (z : ℕ → Ω) :
    |p.harmonicFluctuation w z| ≤ meanPrice (β/2)/t₀ := by
  have hh : |∫ z, p.harmonic 0 w z ∂ν₀| ≤ (195^2/(β/2)+195)/t₀ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => ?_) :
        ∀ᵐ u ∂ν₀, ‖p.harmonic 0 w u‖ ≤ (195^2/(β/2)+195)/t₀)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact p.iso_range h ht u
  exact (abs_sub ..).trans ((add_le_add (p.iso_range h ht z) hh).trans_eq
    (by unfold meanPrice; ring))

end Gauge.Shot
end Critical.Shield.Method.Vary
