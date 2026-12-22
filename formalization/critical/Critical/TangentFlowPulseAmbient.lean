import Critical.TangentFlowPulseWindow
import Critical.TangentFlowSpaceAdapted
import Critical.OriginLocalRate

/-! The ordinary coefficient of an adjusted slot is the original heat measurement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseAmbientInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Tangent.Even Cubic.Warm

theorem pulse_field (h : s.Room w) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : ℕ → Ω) : (h.contact hj hy).field z =
      (h.readTape hj hy).field (m.restoredTape W φ h.data.i s.grid j z) := by
  let a := h.readTape hj hy
  let b := h.contact hj hy
  have hv : a.b.V (m.restoredTape W φ h.data.i s.grid j z) = b.b.V z :=
    (h.play_current j z).trans (h.potential j z)
  rw [← b.field_eq,← a.field_eq,hv]
  rfl

theorem pulse_read (h : s.Room w) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (U : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends) (z : ℕ → Ω) :
    (h.adjustedForm U a hj hy v (Cubic.Warm.sample p)).value z =
      physicalHeatSmoothedKernel (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity)
        ((h.contact hj hy).field z) p := by
  have ht : (h.contact hj hy).S = radiusTime y := by
    change time (-y) = _
    rw [time,neg_neg]
    rfl
  change physicalHeatSmoothedKernel (show 0 < (h.contact hj hy).S/32 by
    have := (h.contact hj hy).positive; positivity) _ _ = _
  simp only [ht]

theorem ambient (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B : ℝ) :
    ∃ D C c : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.data.i.ε^2 ≤ radiusTime y →
    ∀ {N θ f d G : ℝ}, 1 ≤ N → 0 ≤ θ → f ≤ c → D ≤ d → 0 ≤ G →
      C ≤ (radiusTime y)^3*(G*N^d) →
    ∀ (U : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends),
      SlotLocal W (h.adjustedForm U a hj.le hy v (Cubic.Warm.sample p)).value p
        N θ f d (radiusTime y) G := by
  obtain ⟨D,C,c,hD,hC,hc,h₁⟩ := pulse_cone W φ m hprof B
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  let D' := max D (max φ.radius 2)
  have hD' : D ≤ D' := le_max_left _ _
  refine ⟨4*D',C,c/4,by linarith only [hD,hD'],hC,by positivity,?_⟩
  filter_upwards [h₁] with A hA s w h j hj y hy hu N θ f d G hn hθ hf hd hg hcost U a v p
  have he : time (-y) = radiusTime y := by rw [time,neg_neg];rfl
  have ht : 0 < radiusTime y/32 := by have := Alarm.Mass.pos y; positivity
  have he' := hA h hj hy ht (by rw [he]; ring)
  dsimp only at he'
  rw [he] at he'
  have hr : h.data.i.ε^2 ≤ time (-y) := hu.trans_eq he.symm
  have hp := h.read_padding hj hy hr
  rw [he] at hp
  have he'' : PulseCone (h.readTape hj.le hy) ht (Real.sqrt (radiusTime y)) D' C c :=
    ⟨he'.size,fun hR => he'.localize
      ((mul_le_mul_of_nonneg_right hD' (Real.sqrt_nonneg _)).trans hR)⟩
  refine PulseCone.locality h (hj := hj) he'' (Alarm.Mass.pos _) (hD.trans hD') hc hC
    (by linarith only [hf]) hd (hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _))) hn hθ hg hcost p _ ?_
  intro z
  rw [h.pulse_read,h.pulse_field]

end Room
end Gauge
end Critical.Shield.Method.Vary

