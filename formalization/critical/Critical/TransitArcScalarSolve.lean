import Critical.TransitArcScalarWindow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableSolveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem ScalarWindow.solve (w : ScalarWindow W φ m B J R f d₀ C N M hb)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hkin : ‖kinetic (b r)‖ ≤ Meter.radius) (hsmall : ‖kinetic (b r)‖ ≤ H₀/N)
    (hz : AllModes W φ m B J R N) (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (hk : 1 ≤ K) (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M) (hy₀ : -M/100 ≤ y)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let i := g.grid.firstFace z
    let e := arcDirection b r l (σ • L)
    let X := readingVelocity t (b r).2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.Tilt.Initial law₀ (V i z) N (K*σ) (radiusTime z) →
    h.TraceBound e t N σ K →
    h.RotatingRemainders e L t y N σ K 106 ∧
    h.LateResponse e t N σ (K*tailPrice C U R) := by
  intro h t z i e X V h₀ hbound
  obtain ⟨q₁,q₂,hstart,hy',hcut⟩ := w.range p g
  have hh := w.path
  have hj : J ≤ H₀ := by linarith only [w.positive,w.speed]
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
  have hmid := d.scaled_path w.third hk p hi hx fr hs hL hl hm hj w.regular hb q₂ q₁ hstart hy'
    hg' hsp w.left hh.turn hh.law w.step hh.evidence w.mean hh.back hz w.nonnegative w.height
    w.cost w.cap hterm le_rfl w.tilt w.price hsmall h₀ hbound
  have ht : y ≤ 0 := by linarith only [hy,mul_pos q.beta g.pos]
  have hd : h.NearAxis e L t y N σ := d.axis (hu:=hb) p hh.back hi hx fr q₀ hy hs hL hm hl hh.origin
    hh.moving w.third.wide w.left hh.masses hy₀ ht w.positive w.speed hh.ordinary w.right
    w.nonnegative w.height (hterm.mono (mul_le_mul_of_nonneg_right w.terminal hs.le))
    hh.reflected hh.evidence hh.fold hh.angle w.regular hh.turn hh.law w.step hg' hsp
  exact d.prefix_and_late fr.around w.third p w.regular hb hi hx q₁ fr hg' hs hsp w.left hh.evidence
    hh.back w.nonnegative w.height w.cost hterm hU hp hk rfl q₂ w.fixed hkin hsmall hy (hy.trans hcut) hd hmid

end Room
end Gauge
end Critical.Shield.Method.Vary
