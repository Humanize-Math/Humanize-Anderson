import Critical.TransitWideBound
import Critical.OriginTouchSample

/-! The disintegration of the terminal tests uses only the stopped
measurements at the base point and the fixed-reference probes at the very same center. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def WideEstimates (n : ℕ) (J R : ℝ) : Prop :=
  ∃ (e₀ : Gauge.Bounds) (b₀ : Gauge.EndBlock (s.endShot p hu) hw.self_of_nhds
      (Tangent.Radii.radius N A θ 0)),
    let e := b₀.close (Tangent.Radii.count N A θ) e₀
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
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
          WideRequirement b₀ n J R C d x (e.D (Tangent.Radii.count N A θ) x)

end Shooting

def WideTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.WideEstimates h p hu w hg hq s hw n J R

theorem WideTests.slope {hu : β ≤ 1/100000000} {α : ℝ}
    (ht : WideTests W φ m B J R N C θ hu)
    (hc : 1 ≤ C) (hN : C ≤ N)
    (hcov : Gauge.Covered W φ m B J R N)
    (hready : Gauge.SlopeReady W φ m B J R N C hu)
    (hs : Gauge.StrongSafe W φ m B J R N)
    (hv : ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
      (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Gauge.Plate β J A →
      0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
      let h := hw.self_of_nhds
      let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
      h.Activation j (Real.exp (-β*A)) →
      (Seed.product P : Measure (ℕ → Ω)).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
      ∀ e : Gauge.Bounds, s.VaryInputs p hu hw e C)
    (htrack : Gauge.EndControl W φ m B J R N C α)
    (hs₁ : WideControl W φ m.half B J R N C (cost r N))
    (hs₂ : WideControl W φ m.half.half B J R N C (cost r N))
    (hctrl : Pivot.LocalControl W φ m B J R N C r (BothDirections W φ m B J R N C α (cost r N)))
    (hout : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
      ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
        d ∈ (r.tests N n).good u) :
    SlopeSampledTests W φ m B J R N C θ r hu := by
  refine ⟨hout,?_⟩
  intro n ha w hw h₀ A he s hn hp hl hd hr hy h p hg hq
  obtain ⟨e₀,b₀,hh⟩ := ht n ha w hw h₀ A he s hn hp hl hd hr hy h p hg hq
  let e := b₀.close (Tangent.Radii.count N A θ) e₀
  obtain ⟨hstart,hcut⟩ := hs s hr hp hy p
  refine ⟨e,hv hr p hp hg hq hstart hcut e,?_⟩
  intro a b hm hm' hx hx'
  obtain ⟨hi,hiter,hfinal⟩ := hh a b hm hm' hx hx'
  refine ⟨hi,hiter,?_⟩
  have hr' := hready s hr hp hy h p hg hq e a b hm hm' hi
  have hd' := (Gauge.leading_le hp.2.2 (by linarith only [hu])
    (s.pos.trans_le (Gauge.Plate.limits hp s.pos.le).1)).2.trans hc
  intro ρ x P F h₁ h₂ h₃
  have he' := (s.vanish p hu hr e x).mpr ⟨h₁,h₂,h₃⟩
  exact Shooting.finish_after h p hg hq hd' hm hr' hiter hu
    (zero_lt_one.trans_le (hc.trans hN)) hN hcov hctrl h₀ hn he hr ρ he'
    (Shooting.wide_block h p hg hq hd' hm hr' hiter
      htrack hs₁ hs₂ h₀ hn he hr ρ he' b₀ e₀ rfl (hfinal ρ h₁ h₂ h₃))

end Critical.Shield.Method.Vary
