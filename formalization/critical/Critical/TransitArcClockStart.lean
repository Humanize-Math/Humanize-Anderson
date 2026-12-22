import Critical.TransitArcPrefixMesh
import Critical.TransitArcFirstPreamble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcClockStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth


theorem grid_origin (hB : 0 < B) :
    -N-1-Real.log (8*(2+1+B+1))/2 ≤ s.grid.logPoint 0 := by
  have ha : 0 < 8*(2+1+B+1) := by positivity
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),Real.log_sqrt (s.grid.pos 0).le,
    s.grid.start,micro,record_length,Real.log_div (Real.exp_pos _).ne' ha.ne',Real.log_exp]
  linarith only [Nat.floor_le s.pos.le]

def RootWindow (β D M : ℝ) : Prop :=
  ∀ a : Lifts.MatrixData, ‖a‖ ≤ D/M → root a ≤ 1+β/100

theorem root_windows (hb : 0 < β) (D : ℝ) : ∀ᶠ M in atTop, RootWindow β D M := by
  have h₀ : root 0 = 1 := by
    unfold root
    rw [show G (0,0,(0:Lifts.MatrixData)) = 1 by ext i k; simp [G],
      Matrix.det_one,Real.sqrt_one]
  have hw : {a | root a < 1+β/100} ∈ 𝓝 (0:Lifts.MatrixData) :=
    root_cont.continuousAt.preimage_mem_nhds (gt_mem_nhds (by rw [h₀]; linarith only [hb]))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hw
  have hf : Tendsto (fun M : ℝ => D/M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hf.eventually (gt_mem_nhds hε)] with M hM a ha
  exact le_of_lt (he (show a ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right]; exact ha.trans_lt hM))

theorem RootWindow.upper (h : RootWindow β M₀ (scale j)) (hb : 0 < β) (hu : β ≤ 1)
    (e : Ends β M₀ j p z) (ht : u ∈ Icc (0:ℝ) 1) :
    scale j*(couplingAt j p z u)^2 ≤ 2*Real.pi^2*(1+β/16) := by
  have hp := scale_pos j
  have hh := e.time_close ht
  have hh' : (1-2*β/1000)*scale j ≤ time j p z u :=
    (le_div_iff₀ hp).mp (by linarith only [(abs_le.mp hh).1])
  have hy : 0 < time j p z u := (by positivity : 0 < 3/4*scale j).trans_le (clock_range hu hp hh).1
  have ht' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1+β/16 by positivity)
  have he : 1+β/100 ≤ (1+β/16)*(1-2*β/1000) := by
    nlinarith only [hb,mul_le_mul_of_nonneg_left hu hb.le]
  have hj : scale j*root (matrix p z u) ≤ (1+β/16)*time j p z u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ((h _ (e.matrix_close ht)).trans he) hp.le).trans
      ((le_of_eq (mul_assoc _ _ _)).trans ht')
  have ha : 0 ≤ root (matrix p z u) := Real.sqrt_nonneg _
  rw [couplingAt,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hy]
  linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg Real.pi)]

end Gauge
end Critical.Shield.Method.Vary
