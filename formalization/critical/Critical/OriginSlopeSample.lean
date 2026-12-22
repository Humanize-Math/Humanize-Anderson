import Critical.OriginSlopeColumn
import Critical.OriginReadSample

/-! Initial sampled tests with all three zeroth-mode covariance columns
derived from the actual corrected field and the exceptional-set estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originSlopeSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Bounds.SlopeInputs (e : Bounds) (N g C a b : ℝ) : Prop :=
  let α := N^(1/2000:ℝ)
  let M := g*N^(-1/50:ℝ)
  Columns (e.D 0) a b g (C*M) C ∧
  InitialCost (e.F 0) ∧
  e.F 0 (1,a,b,0) ≤ α*g*M/2 ∧
  e.F 0 (0,1,0,0) ≤ 3/100 ∧ e.F 0 (0,0,g,0) ≤ 3/100 ∧
  (∀ u, e.F 0 (0,0,0,u) ≤ 3/100*‖u‖) ∧
  Columns (e.U 0) a b g (α*g^3*M) (α*g^3)

end Gauge
namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def SlopeSampled (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ e : Gauge.Bounds,
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    s.VaryInputs p hu hw e C ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 →
      |(Tangent.Radii.radius N A θ 0)^2*Gauge.initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      e.SlopeInputs N g C a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          EndTest s w n r N θ C d g R x (e.D (Tangent.Radii.count N A θ) x)


end Shooting

structure SlopeSampledTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        Shooting.SlopeSampled h p hu w hg hq s hw n r R



theorem SlopeSampledTests.read {hu : β ≤ 1/100000000}
    (ht : SlopeSampledTests W φ m B J R N C θ r hu)
    (hs : Gauge.StrongSafe W φ m B J R N) (hc : 24 ≤ C)
    (hv : Tangent.Origin.Window φ J C N) (hb : Gauge.BaseWindow φ β J N)
    (hf : Gauge.FirstColumns W φ m B J N hu) (hm : Gauge.MatrixColumn W φ m B J N hu) :
    ReadSampledTests W φ m B J R N C θ r hu := by
  refine ⟨ht.outside,?_⟩
  intro n ha w hw h₀ A he s hfl hh hl hd hr hy h p hg hq
  obtain ⟨e,hs₀,he₀⟩ := ht.inside n ha w hw h₀ A he s hfl hh hl hd hr hy h p hg hq
  refine ⟨e,hs₀,?_⟩
  intro a b h₁ h₂ h₃ h₄
  obtain ⟨h₅,h₆⟩ := he₀ a b h₁ h₂ h₃ h₄
  obtain ⟨h₇,h₈⟩ := hs s hr hh hy p
  obtain ⟨c₁,c₂⟩ := hf hr p hh hb hv hg hq h₇ h₈ e
  have c₃ := hm hr p hh hb hv hg hq h₇ h₈ e
  refine ⟨⟨c₁.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)),c₂,?_,h₅⟩,h₆⟩
  intro H
  exact (c₃ H).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hc])) (norm_nonneg _))

theorem SlopeSampledTests.eventually_expanded {hu : β ≤ 1/100000000}
    (ht : ∀ᶠ N in atTop, SlopeSampledTests W φ m B J R N C θ r hu)
    (hc : 24 ≤ C) (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ExpandedTests W φ m B J R N C θ r hu := by
  refine ReadSampledTests.eventually_expanded ?_ (by linarith only [hc]) hv
    (hs.mono fun _ h => h.jet) hm
  filter_upwards [ht,hs,hv,Gauge.base_window φ β J,Gauge.first_columns W φ m hm B J hu,
    Gauge.matrix_covariance_column W φ m hm B J hu] with N h h₀ h₁ h₂ h₃ h₄
  exact h.read h₀ hc h₁ h₂ h₃ h₄

end Critical.Shield.Method.Vary
