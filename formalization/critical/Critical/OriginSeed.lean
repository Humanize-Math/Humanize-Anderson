import Critical.OriginBaseWindow

/-! Initial moment tests use the original seed on the product
space, the actual centered contact and its forward insertion.
Exceptional samples enter through the zero extension. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotOriginSeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Origin TwoLoop.Return

namespace Gauge
variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds)

def SampleInputs (C : ℝ) : Prop :=
  let T := s.measurements p hu hw e
  let σ := Tangent.Radii.radius N A θ 0
  let P := s.scheduled p hu (Nat.zero_le _)
  let h := hw.self_of_nhds
  ∀ hQ : matrixCube (G w.2.1) (1/8),
    MomentTests (Seed.copy W 0) φ hQ (P.centeredMode h) (P.tangentMode h σ)
      (T.m 0) (Real.exp (-(-w.1))) (stretch N A θ (-w.1)) w.2.1.1 w.2.1.2.1 C (root N)

theorem sample_remainders (hp : w ∈ Plate β J A) (hv : BaseWindow φ β J N)
    (ht : Tangent.Origin.Window φ J C N)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64) (hs : s.SampleInputs p hu hw e C) :
    let T := s.measurements p hu hw e
    Remainders (initialTerms φ w N A θ) (T.m 0) (T.b 0) C
      (root N) w.2.1.2.1 (stretch N A θ (-w.1)) := by
  intro T
  obtain ⟨hl,hb⟩ := Plate.origin hp ht hu p hg hq
  obtain ⟨he,h₀,h₁,hQ,H,hH⟩ := hv hp hu p hl
  let σ := Tangent.Radii.radius N A θ 0
  let z := s.scheduled p hu (Nat.zero_le _)
  let h := hw.self_of_nhds
  have ho : Observed (Seed.product P) (z.centeredMode h) (z.tangentMode h σ)
      (T.m 0) (T.b 0) ((Real.exp (-(-w.1))*stretch N A θ (-w.1))^2) := by
    have hh := z.observed h hw σ
    rw [stretch,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    change Observed _ _ _ _ _ (Real.exp (-(-Real.log σ))^2) at hh
    rw [neg_neg,Real.exp_log (p.pos (Nat.zero_le _))] at hh
    simp only [T,measurements,min_eq_left (Nat.zero_le _)]
    exact hh
  have hm := (hs hQ).cubic ho he h₀ h₁ hl hb
  exact CubicTests.errors (Seed.copy W 0) hm he h₀ h₁ hH hl hb

end Gauge
end Critical.Shield.Method.Vary
