import Critical.TransitArcScalarMeanRoute
import Critical.TransitArcScalarMeanCut
import Critical.TangentDuoSuffixPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcCornerEndInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Cubic.Feed.Scalar (ThirdCap third_cap)

include hw in
theorem PathProbes.last_tiers
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₁ : g.Shot (endTime))
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 < σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he : Cubic.Feed.Early β M) :
    let t := Tangent.Radii.radius N M θ 0
    let r := -(2*β)*M
    let V := h.records t (readingVelocity t x.2.1 e)
    ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
      z ∈ Ico r (endTime) →
        Real.exp (Real.log t-z) ≤ 1/N ∧ ThirdCap law₀ (V n z) N σ (Real.log t) z := by
  intro t r V n hn' z hz hu
  have hr : Real.log t ≤ r :=
    (first_early p).trans (by unfold r; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have ht := hr.trans hu.1
  constructor
  · have hh := (he.small (endTime) le_rfl).trans
      (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
    refine le_trans ?_ hh
    rw [radiusTime,pow_two,← Real.exp_add,Real.exp_le_exp]
    have h₀ : Real.log t ≤ -M/100 := first_early p
    have hu₀ : -(2*β)*M ≤ z := hu.1
    linarith only [h₀,hu₀,mul_le_mul_of_nonneg_right hb g.pos.le,g.pos]
  obtain ⟨z',hz',hz''⟩ := exists_between hu.2
  have h₀ := duo_start p hn
  have q₀ := g.strip_shot ((h₀.trans ht).trans hz'.le) hz''.le
  have hk : n ≤ g.grid.firstFace z' := by
    by_contra! hle
    have hg := g.grid.logPoint_mono (show g.grid.firstFace z'+1 ≤ n from hle)
    exact (not_le.mpr hz') (q₀.arc.2.trans (hg.trans hz.1))
  have hs₀ := g.grid.first_le (hr.trans (g.strip_shot (h₀.trans hr) (hu.1.trans hu.2.le)).arc.2)
  have hc := d.tiers hw p hn hb hi hx w.lift w.moving w.wide hs q₀ q₁ (ht.trans hz'.le) hz''
    w.tiny w.count w.turns fr hg' hsp
  exact third_cap w.wide hs.le ht (hc n ⟨hs₀.trans hn'.1,hk⟩ z hz ⟨ht,hz'.le⟩)

end Room
end Gauge
end Critical.Shield.Method.Vary
