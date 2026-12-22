import Critical.TransitArcScalarAxisEstimate
import Critical.TransitArcLoopCompare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcUniformAxisInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M

variable {h} {s₀ : ℝ} {e : State}

include hw in
theorem LoopTests.uniform
    (d : h.LoopTests s₀ (readingVelocity s₀ x.2.1 e) r y N σ)
    (h₀ : OrdinaryLaw W φ m B J R N) (hm : MovingProbes m) (p : Fit N M θ)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -(2*β)*M) (q₁ : g.Shot (endTime))
    (hn : Cubic.Feed.Wide N) (he : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N) (hσ : 0 ≤ σ) (ht : 0 < s₀)
    (hc : g.TerminalControl x e (Real.exp (β/2*M)*σ))
    (hL : ‖L‖ ≤ σ) (hr : ReflectedLaw W φ m B N) (he₁ : Cubic.Feed.Early β M)
    (hs : Cubic.Feed.fees g.grid.logPoint (h.massSignal s₀ (readingVelocity s₀ x.2.1 e))
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N)
    (q₀ : g.Shot r) (q₂ : g.Shot y) (hy₀ : -3*N ≤ r) (hy₁ : r ≤ y) (hy₂ : y ≤ 0)
    (hms : MassSwitchLaw W φ m B M)
    (hj : Cubic.jumps g.grid.logPoint (h.kineticTrace s₀ (readingVelocity s₀ x.2.1 e))
      (g.grid.firstFace r) (g.grid.firstFace y) ≤ driftScale N σ)
    (hs₀ : ‖q₀.kineticRow h hw s₀ (readingVelocity s₀ x.2.1 e)-L‖ ≤
      σ/Tangent.Origin.root N^2) :
    let X := readingVelocity s₀ x.2.1 e
    Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y
      (fun n t => ‖h.kineticTrace s₀ X n t-L‖ ≤ 106*σ/Tangent.Origin.root N^2) := by
  dsimp only
  let X := readingVelocity s₀ x.2.1 e
  have hg := d.rate hw h₀ hm p hi hx hy q₁ hn he hR hN hσ ht hc hr he₁ hs
  have hly : y ≤ -β*M := hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  rw [← h.kineticTrace_row hw q₀] at hs₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  have hl : ‖h.kineticTrace s₀ X i r‖ ≤ 2*σ := by
    have hu : 1 ≤ Tangent.Origin.root N := by linarith only [hn.2.1]
    have hb := norm_sub_norm_le (h.kineticTrace s₀ X i r) L
    change ‖h.kineticTrace s₀ X i r - L‖ ≤ _ at hs₀
    linarith only [hs₀,hL,hb,div_le_self hσ (one_le_pow₀ (n:=2) hu)]
  have hi' := g.grid.first_le (hy₁.trans q₂.arc.2)
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y
      (fun n t => ‖h.kineticTrace s₀ X n t - h.kineticTrace s₀ X i r‖ ≤
        105*σ/Tangent.Origin.root N^2) := by
    refine Cubic.Feed.integrate_axis (Y:=h.kineticTrace s₀ X) (F:=h.kineticForce s₀ X)
      (M:=h.loopMark s₀ X) (G:=h.loopSpeed s₀ X)
      g.grid.logPoint_mono q₀.arc q₂.arc hi' hy₁ hn hσ hy₀ hy₂ hl ?_ hj ?_
    · intro l hh z hz hu
      have hk := hh.2.trans q₂.bound
      exact ⟨h.kineticTrace_deriv hw hm s₀ X hk hz,h.loopMark_deriv hw hm s₀ X hk hz,
        hg l hh z hz hu⟩
    intro T
    exact hms (t:=s₀) (i:=i) (L:=T) h X hi hx hw q₂ hly hn.1 p.low le_rfl
  intro n hn' t ht' hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h.kineticTrace s₀ X i r) _).trans ?_
  exact (add_le_add (he' n hn' t ht' hu) hs₀).trans (le_of_eq (by ring))

end Room
end Gauge
end Critical.Shield.Method.Vary
