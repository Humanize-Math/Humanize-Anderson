import Critical.TransitArcCellClipped
import Critical.TransitArcCellMove
import Critical.TransitArcCellTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellPairingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "Z₀" => Tape 0


theorem Room.firstDeck_jet {s : Gauge W φ m B M} (h : s.Room (-M,x,0))
    (hk : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024) (L : Coordinates.Kinetic)
    (f g : H₀) (z : ℕ → Ω) :
    let S := Meter.reaction (h.play 0 0) (s.grid.t 0) a
    let V := (h.play 0 0).V
    localEntry (s.firstJet a L x) f g z =
      localEntry (cellForm V (jetLink S (Meter.screenJet (s.grid.t 0) a L)) V)
        f g (h.firstDeck z) := by
  intro S V
  simp only [localEntry,firstJet,cellForm,jetLink,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,(h.firstDeck_value a z).1,
    (h.firstDeck_value a z).2]
  exact (h.first_secure hk ha).symmetric _ _ _

def pairAmount (B J : ℝ) := max (B+3) (2*B*J+J)

theorem FirstCellStep.tape {v : Gauge W φ m B M} (hh : FirstCellStep M N J x x' d)
    (hx : v.Room (-M,x,0)) (hx' : v.Room (-M,x',0)) (hn : 1 ≤ N)
    (hu : M ≤ 2*N) (hd : d ≠ 0) (hJ : 0 ≤ J) (z : Z₀) :
    (Real.exp (-M))^2*(|d| * ‖(hx.play 0 0).V z-(hx'.play 0 0).V z‖) ≤ pairAmount B J := by
  have hw := sq_pos_of_pos (Real.exp_pos (-M))
  have hr := first_relative_change hn hu hw (v.start 0).hb.le hJ hd
    hh.strength hh.mass (hx.firstDeck_dist hx' z)
  refine le_trans ?_ (le_max_right _ _)
  rw [mul_comm (|d|),mul_comm ((Real.exp (-M))^2)]
  exact (le_div_iff₀ hw).mp ((le_div_iff₀ (abs_pos.mpr hd)).mp hr)

end Gauge
end Critical.Shield.Method.Vary
