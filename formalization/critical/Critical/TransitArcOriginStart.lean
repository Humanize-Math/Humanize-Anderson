import Critical.TransitArcOriginAtBase
import Critical.TransitArcOriginScale
import Critical.TransitArcOriginReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {hu : β ≤ 1/100000000}

theorem OriginAtBase.stability (he : OriginAtBase W φ m B J N hu)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (h : g.Room (-M,b r,0)) (p₁ : Fit N M θ)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : 0 ≤ J)
    (hd : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N) :
    let t := Tangent.Radii.radius N M θ 0
    let V := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    ‖(g.scheduled p₁ hu (Nat.zero_le _)).kineticRow h fr.around t V - σ • L‖ ≤
      N^(-(2*δ))*σ/64 := by
  intro t V
  have he' : ‖σ • L‖ ≤ σ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have h₀ := he hi hx fr p₁
  exact (h₀.estimate (v:=arcDirection b r l (σ • L)) (t:=t) p₁.positive.le hj hs.le
    (origin_mass p₁ hm hs) (origin_slope hl hs) he').trans
    (origin_price p₁.positive.le hs.le hd hk)

end Gauge
end Critical.Shield.Method.Vary
