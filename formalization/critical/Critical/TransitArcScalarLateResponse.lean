import Critical.TransitArcScalarLastTiers
import Critical.TransitArcScalarCenter
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarLastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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





open Cubic.Feed.Scalar (Bulk tail_response tailFactor center_magnitude)

def LateBulk (h : g.Room (-M,x,0)) (e : State) (s₀ N σ A : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := -(2*β)*M
  let V := h.records s₀ X
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
    z ∈ Ico r (endTime) → z < endTime-(3/5)*Real.log N →
      Bulk law₀ (V n z) N σ (Real.log s₀) r (endTime) z A

include hw in
theorem PathProbes.late_response
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₁ : g.Shot (endTime))
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 < σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (he : EvidenceLift W φ m B J R f d₀ N)
    (hc : BackLaw W φ m B f d₀ M)
    (hR : 0 ≤ R) (hN : 320*R ≤ H₀)
    (hC : 0 ≤ C) (hterm : g.TerminalControl x e (C*σ))
    (hK : 0 ≤ K) (hp : PairModes W φ m B J R N K)
    (hbulk : h.LateBulk e (Tangent.Radii.radius N M θ 0) N σ A)
    (hq : tailFactor K + 8*(320*R) + 8*K*A ≤ D₀)
    (hd : 2 + 8*(320*R) + 8*K*(1+4*C) ≤ D₀) :
    h.LateResponse e (Tangent.Radii.radius N M θ 0) N σ D₀ := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  let r := -(2*β)*M
  have hr : Real.log t ≤ r :=
    (first_early p).trans (by unfold r; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have ht : r < endTime := by unfold r; linarith only [mul_pos q.beta g.pos]
  have hi₀ := g.grid.first_le (hr.trans (g.strip_shot ((duo_start p hn).trans hr) ht.le).arc.2)
  have hc₀ := d.last_tiers hw w p hn hb hi hx q₁ fr hg' hs hsp he₁
  have hm := d.damped_mass hw p hn hb hi hx he hs w.moving w.wide hR hN hC hterm q₁ hc fr hg' hsp
  intro n hn' z hz hu
  obtain ⟨hl,_⟩ := duo_face g (duo_start p hn) (hr.trans_lt ht) hn'.2
  obtain ⟨hz₀,hz₁⟩ := hc₀ n hn' z hz hu
  have hp₀ := hp.zero p hi hx h t X hl hz
  have hv := center_magnitude hs (h.scalar_exact hw t X hl.le hz hs)
  have h₀ := h.ordinary_sharp t X hl.le hz hi hx p hR
  have h₁ := hm n ⟨hi₀.trans hn'.1,hn'.2⟩ z hz ⟨hr.trans hu.1,hu.2.le⟩
  exact tail_response w.wide hs hK hC hu.2.le hz₀ hp₀ hv.le h₀ h₁ hz₁
    (hbulk n hn' z hz hu) hq hd

end Room
end Gauge
end Critical.Shield.Method.Vary
