import Critical.TransitArcCellTest
import Critical.TransitArcCellInverse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellMoveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


theorem first_time (s : Gauge W φ m B M) : s.grid.t 0 ≤ (Real.exp (-M))^2 := by
  have he := micro_sq_le (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb (record s.pos 0).i
  rw [record_scale] at he
  exact s.grid.start.trans_le he

theorem first_relative_change {R w c b : ℝ} (hn : 1 ≤ N) (hu : M ≤ 2*N)
    (ht : 0 < w) (hb : 0 ≤ B) (hJ : 0 ≤ J) (hd : d ≠ 0)
    (h₁ : |d*b| ≤ J/Real.sqrt N) (h₂ : |d*c*w| ≤ J/Real.sqrt N)
    (hr : R ≤ B/w/(1/Real.sqrt M) * |b| + |c|) :
    R ≤ ((2*B*J+J)/w)/|d| := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans_le hn)
  have he : Real.sqrt M ≤ 2*Real.sqrt N := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hn)]
    linarith only [hu,hn]
  have hc : |d| * |c| ≤ J/w := by
    rw [abs_mul,abs_mul,abs_of_pos ht] at h₂
    rw [le_div_iff₀ ht]
    exact h₂.trans (div_le_self hJ (by simpa using Real.sqrt_le_sqrt hn))
  apply (le_div_iff₀ (abs_pos.mpr hd)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
  rw [mul_add,mul_left_comm,← abs_mul,add_div]
  refine add_le_add ?_ hc
  rw [one_div,div_inv_eq_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B/w)) h₁
    (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

theorem FirstCellStep.change {v : Gauge W φ m B M} (hh : FirstCellStep M N J x x' d)
    (hx : v.Room (-M,x,0)) (hx' : v.Room (-M,x',0)) (hn : 1 ≤ N)
    (hu : M ≤ 2*N) (hd : d ≠ 0) (hJ : 0 ≤ J) (z : ℕ → Ω) :
    ‖(v.gridPhase 0 x').V z - (v.gridPhase 0 x).V z‖ ≤
      ((2*B*J+J)/(v.grid.t 0))/|d| := by
  have hb := (v.start 0).hb
  rw [norm_sub_rev,hx.gridPhase_eq,hx'.gridPhase_eq]
  exact (first_relative_change hn hu (sq_pos_of_pos (Real.exp_pos _)) hb.le hJ hd
    hh.strength hh.mass (hx.source_dist hx' z)).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (v.grid.pos 0) v.first_time) (abs_nonneg _))

end Gauge
end Critical.Shield.Method.Vary
