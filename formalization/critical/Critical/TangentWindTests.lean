import Critical.TangentStartTests
import Critical.TangentWindActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentWindTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


open Tangent.Origin

namespace Gauge

def windBlock (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds) : Bounds :=
  let σ := Tangent.Radii.radius N A θ 0
  let r := s.scheduled p hu (Nat.zero_le _)
  { e with F := fun j => if j = 0 then
    Shot.firstFourth (r.pairedSymbol hw.self_of_nhds hw σ) σ else e.F j }

def Bounds.Cubic (e : Bounds) (N g a b : ℝ) : Prop :=
  let α := N^(1/2000:ℝ)
  let M := g*N^(-1/50:ℝ)
  Columns (e.U 0) a b g (α*g^3*M) (α*g^3)

end Gauge

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def WindEstimates (n : ℕ) (J R : ℝ) : Prop :=
  ∃ (e₀ : Gauge.Bounds) (b₀ : Gauge.EndBlock (s.endShot p hu) hw.self_of_nhds
      (Tangent.Radii.radius N A θ 0)),
    let e := b₀.close (Tangent.Radii.count N A θ) (s.openBlock p hu hw (s.windBlock p hu hw e₀))
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 →
      |(Tangent.Radii.radius N A θ 0)^2*Gauge.initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      e.Cubic N g a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          WideRequirement b₀ n J R C d x (e.D (Tangent.Radii.count N A θ) x)

end Shooting

def WindTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.WindEstimates h p hu w hg hq s hw n J R


theorem WindTests.start (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000)
    (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {R θ : ℝ},
      Gauge.StrongSafe W φ m B J R N → WindTests W φ m B J R N C θ hu →
      StartTests W φ m B J R N C θ hu := by
  filter_upwards [Gauge.Shot.fourth_uniform W φ m B J hu hc] with N hf
  intro R θ hs ht n ha w hw h₀ A he s hn hp hl hx hr hy h p hg hq
  obtain ⟨e,b₀,hh⟩ := ht n ha w hw h₀ A he s hn hp hl hx hr hy h p hg hq
  obtain ⟨hstart,hfail⟩ := hs s hr hp hy p
  have ha₀ := s.pos
  have hF := hf hr p hp hstart (hfail.trans
    (Real.exp_le_exp.mpr (by linarith only [ha₀] : -100*A ≤ -A)))
  refine ⟨s.windBlock p hu hr e,b₀,?_⟩
  dsimp only
  intro a b hm hm' hx' ht'
  obtain ⟨hi,hiter,hfinal⟩ := hh a b hm hm' hx' ht'
  obtain ⟨hl,hm,hn,hv⟩ := hF.2 a b hm' hm.slope
  exact ⟨⟨hF.1,hl,hm,hn,hv,hi⟩,hiter,hfinal⟩

end Critical.Shield.Method.Vary
