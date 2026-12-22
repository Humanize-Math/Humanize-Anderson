import Critical.OriginPointReal

/-! Initial samples with no assumed inverse estimate or
first-moment columns. Only the variance columns and the nonlinear
Wick and short-mode errors remain in these initial tests. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

open Match
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Row E} {X : Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ}

structure WickSteps (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8))
    (X : Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) (f : Row E) (ε ℓ c g C t : ℝ) : Prop where
  first : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    let F := field W φ hQ ε ℓ c g a w
    ∀ᶠ h in 𝓝[≠] (0:ℝ),
      (ε*ℓ)^2*(∫ z, ‖((h*U a w z:ℝ):ℂ)-(F h z-F 0 z)‖ ∂(P : Measure Ω)) ≤
        |h| * (t^2*(g*ℓ^2)^4)
  second : ∀ a w, |a| ≤ 2*C*(g*ℓ^2)^2 → |w| ≤ (2+C)*(g^2)^2 →
    f (1,a,w,0) = 0 →
    let Y := centeredField W φ hQ ε ℓ c g a w
    let α := g*ℓ^2
    SquareBound (P : Measure Ω) (U a w) (t*α) ∧
    SquareBound (P : Measure Ω) (fun z => (X z:ℂ)-Y 0 z) (t*α^4/16) ∧
    ∀ᶠ h in 𝓝[≠] (0:ℝ), SquareBound (P : Measure Ω)
      (fun z => deviation h (U a w z) (Y 0 z) (Y h z)) (|h| * (t*α^4/16))

end Critical.Tangent.Origin

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPointSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop.Return

variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds)

def WickInputs (C : ℝ) : Prop :=
  let T := s.measurements p hu hw e
  let σ := Tangent.Radii.radius N A θ 0
  let P := s.scheduled p hu (Nat.zero_le _)
  let h := hw.self_of_nhds
  ∀ hQ : matrixCube (G w.2.1) (1/8),
    WickSteps (Seed.copy W 0) φ hQ (P.centeredMode h) (P.tangentMode h σ)
      (T.m 0) (Real.exp (-(-w.1))) (stretch N A θ (-w.1)) w.2.1.1 w.2.1.2.1 C (root N)

def PointInputs (C a b : ℝ) : Prop :=
  let T := s.measurements p hu hw e
  let g := w.2.1.2.1
  let α := N^(1/2000:ℝ)
  let M := g*N^(-1/50:ℝ)
  |T.b 0 (0,1,0,0)| ≤ C*g^2 ∧
  |T.b 0 (0,0,g,0)-g| ≤ (1/20)*g ∧
  (∀ H, |T.b 0 (0,0,0,H)| ≤ C*g^2*‖H‖) ∧
  Columns (e.D 0) a b g (C*M) C ∧
  InitialCost (e.F 0) ∧
  ShortTests (s.initialSpectrum p hu hw (1,a,b,0) - initialMode φ w N A θ b)
    (α*g*M/2 - e.F 0 (1,a,b,0)) ∧
  e.F 0 (0,1,0,0) ≤ 3/100 ∧ e.F 0 (0,0,g,0) ≤ 3/100 ∧
  (∀ u, e.F 0 (0,0,0,u) ≤ 3/100*‖u‖) ∧
  Columns (e.U 0) a b g (α*g^3*M) (α*g^3)

end Gauge

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def PointSampled (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ e : Gauge.Bounds,
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    s.WickInputs p hu hw e C ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 →
      |(Tangent.Radii.radius N A θ 0)^2*Gauge.initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      s.PointInputs p hu hw e C a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          EndTest s w n r N θ C d g R x (e.D (Tangent.Radii.count N A θ) x)

theorem point_sampled (hp : w ∈ Gauge.Plate β J A)
    (hsafe : Gauge.FieldSafe W φ m B J R N) (hh : Gauge.FirstMass W φ m B J N hu)
    (htp : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (ht : PointSampled h p hu w hg hq s hw n r R) :
    FieldSampled h p hu w hg hq s hw n r R := by
  obtain ⟨e,hl,hb⟩ := ht
  obtain ⟨ha,hv⟩ := hsafe s hw hp htp p
  obtain ⟨h₁,h₂,h₃⟩ := hh s hw p hp hq ha hv e
  refine ⟨e,fun hQ => ⟨h₁,(hl hQ).first,(hl hQ).second⟩,?_⟩
  intro a b hm ha h₀ hc
  obtain ⟨⟨hi,hj,hk,hl⟩,hu⟩ := hb a b hm ha h₀ hc
  exact ⟨⟨⟨h₁,h₂,h₃,hi,hj,hk⟩,hl⟩,hu⟩

end Shooting

structure PointSampledTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (r : Rules) (hu : β ≤ 1/100000000) : Prop where
  outside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w, d ∈ (r.tests N n).good u
  inside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.PointSampled h p hu w hg hq s hw n r R


theorem PointSampledTests.sampled {hu : β ≤ 1/100000000}
    (ht : PointSampledTests W φ m B J R N C θ r hu)
    (hs : Gauge.FieldSafe W φ m B J R N) (hh : Gauge.FirstMass W φ m B J N hu) :
    FieldSampledTests W φ m B J R N C θ r hu := by
  refine ⟨ht.outside,?_⟩
  intro n ha w hw h₀ A he s hf hp hl hd hr hy h p hg hq
  exact Shooting.point_sampled h p hu w hg hq s hr hp hs hh hy
    (ht.inside n ha w hw h₀ A he s hf hp hl hd hr hy h p hg hq)

theorem PointSampledTests.eventually_sampled {hu : β ≤ 1/100000000}
    (ht : ∀ᶠ N in atTop, PointSampledTests W φ m B J R N C θ r hu)
    (hs : ∀ᶠ N in atTop, Gauge.FieldSafe W φ m B J R N) :
    ∀ᶠ N in atTop, FieldSampledTests W φ m B J R N C θ r hu := by
  filter_upwards [ht,hs,Gauge.first_mass W φ m B J hu] with N h h₀ h₁
  exact h.sampled h₀ h₁

end Critical.Shield.Method.Vary
