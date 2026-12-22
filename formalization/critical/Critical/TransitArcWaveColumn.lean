import Critical.TransitArcWaveLocal
import Critical.TransitArcOutputAssemble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPlaneDistanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Return
variable {k : Grid 4} {t : ℝ}


local notation "E₀" => UnitTorusL2
local notation "μ" => (volume : Measure UnitTorus)
variable {R : ℝ} {a : UnitTorus}



local notation "e" => torusOperatorMode 1
variable (hj : s.grid.firstFace y < s.grid.k) {U : ℝ} (hu : 0 ≤ U)
    (hu' : U ≤ (h.contact p.bound p.arc).S*Real.sqrt (h.contact p.bound p.arc).S)
    (hr : s.IsoRitz h hj p.arc U)
    (hn : 0 < n) (hq : 1/(n:ℝ) ≤ Real.sqrt (h.contact p.bound p.arc).S)
    (hn' : (n:ℝ)*Real.sqrt (h.contact p.bound p.arc).S ≤ 2)

include hu hu' hr hn hq hn' in
theorem phase_green (hk : lowProbe k) (z : ℕ → Ω) :
    |‖(a₀).fixedG z (e k)‖ - ‖(a₀).fixedG z unitVector‖| ≤
      4*phaseCost (β/2)*A^6*(a₀).S*Real.sqrt (a₀).S := by
  have hp := phaseCost_pos (half_pos q.beta)
  have ht := (a₀).positive
  have hs := h.shot_unit hj p.arc
  let D := phaseCost (β/2)*A^6*(a₀).S^2*Real.sqrt (a₀).S
  have hd : 0 ≤ D := by unfold D; positivity
  refine (output_assemble hn hd ?_).trans ?_
  · intro i
    let x := unitCoarseGridCentre n i
    refine ⟨turn k x,turn_norm _ _,?_⟩
    rw [← map_smul,← map_sub]
    refine output_dual i (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hs) hn hq _ hd ?_
    intro g hg hw
    rw [p.harmonic_symmetric h z]
    exact p.phase_local h hj hu hu' hr hk z g hg hw
  have hx := pow_le_pow_left₀ (by positivity) hn' 2
  rw [mul_pow,Real.sq_sqrt ht.le] at hx
  calc
    _ = ((n:ℝ)^2*(a₀).S)*(phaseCost (β/2)*A^6*(a₀).S*Real.sqrt (a₀).S) := by
      unfold D; ring
    _ ≤ 2^2*(phaseCost (β/2)*A^6*(a₀).S*Real.sqrt (a₀).S) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by ring

private theorem two_products {a b u v C D E F : ℝ} (ha : |a| ≤ C) (hb : |a-b| ≤ D)
    (hu : |u-v| ≤ E) (hv : |v| ≤ F) :
    |a*u-b*v| ≤ C*E+D*F := by
  rw [show a*u-b*v = a*(u-v)+(a-b)*v by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb))

def columnCost (β : ℝ) := 520*phaseCost (β/2)+129/(β/2)

include hu hu' hr hn hq hn' in
theorem phase_column (hk : lowProbe k) (z : ℕ → Ω) :
    |‖p.fixedColumn h k z‖ - ‖p.fixedColumn h 0 z‖| ≤
      columnCost β*A^6*Real.sqrt (a₀).S := by
  have hp := phaseCost_pos (half_pos q.beta)
  have ht := (a₀).positive
  have hs := h.shot_unit hj p.arc
  have hb := half_pos q.beta
  have he := p.phase_green h hj hu hu' hr hn hq hn' hk z
  have hv := ((a₀).fixedG z).le_of_opNorm_le ((a₀).fixed_spec h.near q.short z).2 unitVector
  rw [show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,mul_one] at hv
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  rw [p.fixedColumn_zero h,fixedColumn,marked,norm_smul,norm_smul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,← p.scan_time h,
    abs_of_pos (refSum_pos ht hx k),abs_of_pos (refSum_pos ht hx 0)]
  refine (two_products (wave_scale hk ht hs) (wave_shift hk ht) he
    (by rw [abs_of_nonneg (norm_nonneg _)]; exact hv :
      |‖(a₀).fixedG z unitVector‖| ≤ (a₀).S/(β/2))).trans ?_
  have h₀ : (a₀).S ≤ Real.sqrt (a₀).S :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left ht.le hs)
  have h₁ := h₀.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
    (one_le_pow₀ (n:=6) (by linarith only [s.large] : 1 ≤ A)))
  unfold columnCost
  rw [add_mul,add_mul]
  exact add_le_add (le_of_eq (by field_simp; ring)) ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₁ hb.le) (by norm_num : (0:ℝ) ≤ 129)).trans_eq (by ring))

end Gauge.Shot
end Critical.Shield.Method.Vary
