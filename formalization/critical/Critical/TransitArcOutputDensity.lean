import Critical.TransitArcOutputBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOutputDensityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem cube_bound {x c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hb : x ≤ 195*c) :
    |x^2/(2*c)| ≤ 195^2*c := by
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity : 0 < 2*c)]
  linarith only [pow_le_pow_left₀ hx hb 2,sq_nonneg c]

private theorem cube_error {x y c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : x ≤ 195*c) (hb' : y ≤ 195*c) (he : |x-y| ≤ 195*(3*U)) :
    |x^2/(2*c)-y^2/(2*c)| ≤ 195^2*3*U := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*c),div_le_iff₀ (by positivity : 0 < 2*c),
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  exact (mul_le_mul (add_le_add hb hb') he (abs_nonneg _) (by positivity)).trans_eq (by ring)

def outputScale (β A S : ℝ) := 2*(slotConst (β/2)*A^4*S)

def outputDensity (u : Cubes n) (z : ℕ → Ω) :=
  ‖output u (p.fixedColumn h 0 z)‖^2 / outputScale β A (a₀).S

theorem outputDensity_meas (u : Cubes n) : Measurable (p.outputDensity h u) :=
  (((Strip.output_cont u).measurable.comp (p.fixedColumn_meas h 0)).norm.pow_const 2).div_const _

include hn hq hu hu' hr in
theorem outputDensity_bound (u : Cubes n) (z : ℕ → Ω) :
    |p.outputDensity h u z| ≤ (195^2*slotConst (β/2))*A^4*(a₀).S := by
  have hp := slotConst_pos (half_pos q.beta)
  have he := s.pos
  have hs := (a₀).positive
  exact (cube_bound (by positivity) (norm_nonneg _) (p.output_bound h hj hu hu' hr hn hq u z)).trans_eq
    (by ring)

include hn hq hu hu' hr in
theorem outputDensity_difference (u : Cubes n) (z z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj p.arc) (unitCoarseGridCentre n u),
       (m.data W φ h.data.i s.grid j₀ (restore W z) a b).re =
       (m.data W φ h.data.i s.grid j₀ (restore W z') a b).re) :
    |p.outputDensity h u z - p.outputDensity h u z'| ≤ 195^2*3*U := by
  have hp := slotConst_pos (half_pos q.beta)
  have he := s.pos
  have hs := (a₀).positive
  have hb := p.output_bound h hj hu hu' hr hn hq u
  exact cube_error (by positivity) (norm_nonneg _) (norm_nonneg _) (hb z) (hb z')
    ((abs_norm_sub_norm_le ..).trans (p.output_difference h hj hu hr hn hq u z z' hh))

def outputSquare (z : ℕ → Ω) := ‖p.fixedColumn h 0 z‖^2

theorem outputDensity_sum (hn : 0 < n) (z : ℕ → Ω) :
    ∑ i : Cubes n, p.outputDensity h i z = p.outputSquare h z / outputScale β A (a₀).S := by
  simp only [outputDensity,← Finset.sum_div,output_energy hn,outputSquare]

end Gauge.Shot
end Critical.Shield.Method.Vary
