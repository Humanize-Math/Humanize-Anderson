import Critical.TransitArcOriginForce
import Critical.TransitArcOriginStart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Room.ArcForces (h : g.Room (-M,x,0)) (v : State) (y N σ : ℝ) : Prop :=
  ∃ θ, Fit N M θ ∧
    let t := Tangent.Radii.radius N M θ 0
    h.ForceBounds t (readingVelocity t x.2.1 v) (Real.log t) y N σ

theorem Room.ArcForces.row {h : g.Room (-M,b r,0)}
    (e : h.ArcForces (arcDirection b r l (σ • L)) y N σ)
    (he : OriginAtBase W φ m B J N hu) (hmove : MovingProbes m)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (q₀ : g.Shot y) (hy : -M/100 ≤ y) (ht : y ≤ 0)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : 0 ≤ J)
    (hd : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N) :
    h.RowBalance q₀ fr.around (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) := by
  obtain ⟨θ,p₁,hf⟩ := e
  let t := Tangent.Radii.radius N M θ 0
  let v := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
  let p := g.scheduled p₁ hu (Nat.zero_le _)
  have hr : -3*N ≤ Real.log t := (Real.le_log_iff_exp_le (p₁.pos (Nat.zero_le _))).mpr p₁.origin.1
  have hh : 320 ≤ Tangent.Origin.root N := by linarith only [hk,hj]
  have h₀ := he.stability hi hx fr h p₁ hs hL hm hl hj hd hk
  have h₁ := hf.compare fr.around hmove p q₀ hr ((first_early p₁).trans hy) ht
    p₁.positive.le hh hs.le hd
  refine ⟨t,p₁.pos (Nat.zero_le _),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (p.kineticRow h fr.around t v) _).trans
    ((add_le_add h₁ h₀).trans_eq (by ring))

end Gauge
end Critical.Shield.Method.Vary
