import Critical.TransitArcCellMove

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellLinkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def linkCost (q : Plan β) (B J : ℝ) :=
  16*(1+q.setup.potential/(β/2))+(2*B*J+J)/(β/2)

theorem linkCost_nn (q : Plan β) (hb : 0 ≤ B) (hJ : 0 ≤ J) :
    0 ≤ linkCost q B J := by
  have hp := q.setup.bound
  have hβ := q.beta
  unfold linkCost
  positivity

theorem FirstCellStep.link {v : Gauge W φ m B M} (hh : FirstCellStep M N J x x' d)
    (hx : v.Room (-M,x,0)) (hx' : v.Room (-M,x',0)) (hn : 1 ≤ N)
    (hu : M ≤ 2*N) (hd : d ≠ 0) (hJ : 0 ≤ J)
    (hG : ∀ i j, |d| * |G x i j-G x' i j| ≤ 2)
    (hs : Meter.Secure (v.gridPhase 0 x) (v.grid.t 0) a (v.grid.t 0/(β/2)))
    (hs' : Meter.Secure (v.gridPhase 0 x') (v.grid.t 0) a (v.grid.t 0/(β/2))) :
    CellLink (cellDiff d (Meter.reaction (v.gridPhase 0 x) (v.grid.t 0) a)
      (Meter.reaction (v.gridPhase 0 x') (v.grid.t 0) a)) (v.grid.t 0/(β/2)*linkCost q B J) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hb := (v.start 0).hb
  have ht := v.grid.pos 0
  have hp := abs_pos.mpr hd
  have hβ := q.beta
  refine ⟨fun f => ?_,mul_nonneg hs.amount.le (linkCost_nn q hb.le hJ),fun z => ?_⟩
  · exact ((continuous_const (y := (d:ℂ))).smul (continuous_id (X := H₀))).measurable.comp
      (((Meter.reaction_link hs).meas f).sub ((Meter.reaction_link hs').meas f))
  have hm (i j) : |hx'.data.G i j - hx.data.G i j| ≤ 2/|d| := by
    rw [hx'.point_eq.2.2,hx.point_eq.2.2,abs_sub_comm,le_div_iff₀ hp,mul_comm]
    exact hG _ _
  have hv (z : ℕ → Ω) : ‖(v.gridPhase 0 x).V z‖ ≤ q.setup.potential/v.grid.t 0 := by
    rw [v.grid.start]
    exact hx.gridPhase_bound (Nat.zero_le _) z
  have hz := Meter.reaction_two_rates hs' hs (div_nonneg q.setup.bound ht.le)
    (by positivity : 0 ≤ (2*B*J+J)/v.grid.t 0/|d|) (by positivity : 0 ≤ 2/|d|) hv (hh.change hx hx' hn hu hd hJ)
    hx'.cube hx.cube (hx'.principal_gridPhase 0) (hx.principal_gridPhase 0) hm z
  rw [cellDiff]
  refine le_trans (norm_smul_le (d:ℂ) (Meter.reaction (v.gridPhase 0 x) (v.grid.t 0) a z -
    Meter.reaction (v.gridPhase 0 x') (v.grid.t 0) a z)) ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hz hp.le).trans_eq (by
    unfold linkCost
    field_simp
    ring)

end Gauge
end Critical.Shield.Method.Vary
