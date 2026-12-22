import Critical.TransitFlatSurvey
import Critical.TransitFlatScalar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackClosingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

local notation "endTime" => -β*M
local notation "Input" => ℝ × State × State

def TerminalControl (g : Gauge W φ m B M) (x e : State) (U : ℝ) : Prop :=
  ∀ (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)
    (p : g.Shot (endTime)), |radiusTime (endTime)*p.physicalRow h hw 0 (0,e,0)| ≤ U

variable {e : State} {U : ℝ}

theorem TerminalControl.rescale (d : g.TerminalControl x e U)
    (a : ℝ) : g.TerminalControl x (a • e) (|a| * U) := by
  intro h hw p
  have he : ((0:ℝ),a • e,(0:State)) = a • ((0,e,0):Input) := by
    simp only [Prod.smul_mk,smul_zero]
  rw [he,map_smul,smul_eq_mul,mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (d h hw p) (abs_nonneg _)

theorem TerminalControl.unscale {a : ℝ} (ha : a ≠ 0)
    (d : g.TerminalControl x (a • e) (|a| * U)) : g.TerminalControl x e U := by
  have he := d.rescale a⁻¹
  rwa [inv_smul_smul₀ ha,abs_inv,inv_mul_cancel_left₀ (abs_ne_zero.mpr ha)] at he

theorem TerminalControl.mono (d : g.TerminalControl x e U) (hu : U ≤ A) :
    g.TerminalControl x e A := fun h hw p => (d h hw p).trans hu

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {h : g.Room (-M,x,0)}

theorem FlatSurvey.terminal (d : FlatSurvey h C U e)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    g.TerminalControl x e (1601*U) := by
  obtain ⟨Γ,I,mi,r,z,hr,_⟩ := d
  let X := fixedColumn r.start x.2.1 e
  have hg : 0 < x.2.1 := r.plan.coupling.trans_eq r.coupling
  have he : |X.2.2.1/r.plan.g| + ‖X.2.2.2‖ ≤ 1601*U := by
    rw [r.coupling]
    exact stationary_price hg e hv
  have hu := hr.walk.input
  have hs := hr.walk.size
  have ht := hr.walk.close_stationary hr.initial rfl he
  have hl : |(r.rows z).m r.plan.J X| ≤ 1601*U := by
    refine hr.walk.target.trans ((div_le_iff₀ (by linarith only [hs] :
        0 < 100*r.plan.C)).mpr ?_)
    change 1601*U + |X.2.1| + ((r.rows z).series X).largest r.plan.J ≤ _
    change |X.2.1| + ((r.rows z).series X).largest r.plan.J ≤ _ at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hs hu,hu]
  intro h' hw p
  change |(r.shot r.plan.J).massRow h r.around r.start X| ≤ 1601*U at hl
  have hp : 0 < r.start := (Real.exp_pos _).trans_le r.length
  rw [Shot.mass_physical,show forward r.start x.2.1 X = -((0,e,0) : Input) from
    fixedColumn_eq hp hg e,map_neg,mul_neg,abs_neg] at hl
  have aux {y : ℝ} (hy : y = endTime) (q₀ : g.Shot y)
      (hh : |radiusTime y * q₀.physicalRow h r.around 0 (0,e,0)| ≤ 1601*U) :
      |radiusTime (endTime)*p.physicalRow h' hw 0 (0,e,0)| ≤ 1601*U := by
    subst y
    exact hh
  exact aux r.last (r.shot r.plan.J) hl

end Gauge
end Critical.Shield.Method.Vary
