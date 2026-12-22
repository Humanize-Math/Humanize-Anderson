import Critical.TransitArcBackClosing
import Critical.TransitArcMassRegular
import Critical.SpatialRestartOrbitInput
import PaperAlignment.SecantStart

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantNaturalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : v.Room (-L,x,0)}
  {e : State} {U : ℝ} {d : FlatTape h Γ I} {z₀ : Bounds}

/-- Only the terminal block, not the two extra intermediate times, is
needed for this estimate. -/
theorem FlatTape.Estimates.secant_terminal (hr : d.Estimates z₀ C U e)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    v.TerminalControl x e (1601*U) := by
  let X := fixedColumn d.start x.2.1 e
  have hg : 0 < x.2.1 := d.plan.coupling.trans_eq d.coupling
  have he : |X.2.2.1/d.plan.g| + ‖X.2.2.2‖ ≤ 1601*U := by
    rw [d.coupling]
    exact stationary_price hg e hv
  have hu := hr.walk.input
  have hs := hr.walk.size
  have ht := hr.walk.close_stationary hr.initial rfl he
  have hl : |(d.rows z₀).m d.plan.J X| ≤ 1601*U := by
    refine hr.walk.target.trans ((div_le_iff₀ (by linarith only [hs] :
        0 < 100*d.plan.C)).mpr ?_)
    change 1601*U + |X.2.1| + ((d.rows z₀).series X).largest d.plan.J ≤ _
    change |X.2.1| + ((d.rows z₀).series X).largest d.plan.J ≤ _ at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hs hu,hu]
  intro h' hw p
  change |(d.shot d.plan.J).massRow h d.around d.start X| ≤ 1601*U at hl
  have hp : 0 < d.start := (Real.exp_pos _).trans_le d.length
  rw [Shot.mass_physical,show forward d.start x.2.1 X = -((0,e,0) : Input) from
    fixedColumn_eq hp hg e,map_neg,mul_neg,abs_neg] at hl
  have aux {y : ℝ} (hy : y = (-β*L)) (q₀ : v.Shot y)
      (hh : |radiusTime y * q₀.physicalRow h d.around 0 (0,e,0)| ≤ 1601*U) :
      |radiusTime ((-β*L))*p.physicalRow h' hw 0 (0,e,0)| ≤ 1601*U := by
    subst y
    exact hh
  exact aux d.last (d.shot d.plan.J) hl

/-- Estimated from the same recurrence before restricting the number of grid times. -/
def SecantWalk (v : Gauge W φ m B L) (x e : State) (C U : ℝ) : Prop :=
  ∃ (h : v.Room (-L,x,0)) (Γ I : Type) (_ : MeasurableSpace Γ)
    (d : FlatTape h Γ I) (z : Bounds),
    d.Estimates z C U e ∧ d.Begins z ∧ d.plan.C ≤ C

theorem SecantWalk.bounds (hh : v.SecantWalk x e C U)
    (hu : 0 ≤ U) (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    massWeight L*|e.1| ≤ 4*(2*C+1)*(1601*U) ∧ v.TerminalControl x e (1601*U) := by
  obtain ⟨_,_,_,_,_,_,hd,hb,hc⟩ := hh
  exact ⟨hd.mass_weight hv hb hc hu,hd.secant_terminal hv⟩


end Gauge
end Critical.Shield.Method.Vary
