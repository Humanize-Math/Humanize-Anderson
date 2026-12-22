import Critical.TransitArcScalarStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}



open Cubic.Feed (endPrice traceBudget)

theorem ScalarWindow.rates (w : ScalarWindow W φ m B J R f d₀ C N M hb)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hz : WholeModes W φ m B J R N) (ha : WholeAngle W φ m B J R N)
    (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (hu : 4*C ≤ H₀^20) (hlog : 100*Real.log N ≤ N)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let t := Tangent.Radii.radius N M θ 0
    let e := arcDirection b r l (σ • L)
    let V := traceBudget C R U
    fr.around.self_of_nhds.TraceRate e t N σ V ∧
      fr.around.self_of_nhds.TraceBound e t N σ (endPrice V 2) := by
  let h := fr.around.self_of_nhds
  let e := arcDirection b r l (σ • L)
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t (b r).2.1 e
  have hh := w.path
  have hh₀ : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh₀
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p).2.1
    rw [hh₀] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [w.large]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed p hm hs hL hl (w.mass.trans he') (w.large.trans he')
  have ho : OriginAtBase W φ m B J N hb := hh.origin
  have hstart := ho.stability hi hx fr h p hs hL hm hl w.positive
    (by norm_num : (0:ℝ) < 1/200) w.speed
  have hinit : ‖(g.scheduled p hb (Nat.zero_le _)).kineticRow h fr.around t X‖ ≤ 2*σ := by
    have hh' : h.RowBalance (g.scheduled p hb (Nat.zero_le _)) fr.around
        e L σ (N^(-(2*(0:ℝ)))) := ⟨t,p.pos (Nat.zero_le _),hstart.trans (by
            have := zero_lt_one.trans p.positive
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))⟩
    exact hh'.kinetic_small (p.pos (Nat.zero_le _)) hL hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos p.positive.le (by norm_num))
  exact d.kinetic_path fr.around p w.regular hb hi hx hh.evidence hs hh.moving
    w.third.wide w.nonnegative w.height w.cost hterm (w.range p g).1 hh.back fr hg' hsp w.left
    hz ha hU hp hh.turn hh.law w.step hh.fold hu hlog zero_le_two hinit

end Room
end Gauge
end Critical.Shield.Method.Vary
