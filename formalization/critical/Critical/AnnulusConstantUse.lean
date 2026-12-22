import Critical.AnnulusConstantFirst

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)


local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}

include b in
theorem radius_upper (hk : k ≤ endIndex) :
    Real.log (r k) ≤ -A/100 := by
  obtain ⟨hl,hr⟩ := b.fit.brackets hk
  have ha := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk)) b.fit.width.le
  rw [Real.log_le_iff_le_exp (b.fit.pos hk)]
  exact hr.trans (Real.exp_le_exp.mpr (by unfold Tangent.Radii.phase; linarith only [ha]))

def feedbackCost (hk : k ≤ endIndex) : ℝ :=
  let p := s.scheduled b.fit b.small hk
  let j := level s N θ k
  |∫ z in (h₀).safe j, p.tested (h₀) ((h₀).feedback j) z ∂ν₀|

def Calibrated (hk : k ≤ endIndex) : Prop :=
  let p := s.scheduled b.fit b.small hk
  let g := w.2.1.2.1
  let D := p.calibration (h₀)
  p.denominator (h₀) = D ∧ g/4 ≤ -D ∧ -D ≤ g*((2/β)^2 + 1/4)

theorem calibrate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hr : 0 ≤ R) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
    ∀ {A θ C : ℝ} {w : Input} {s : Gauge W φ m B A} (b : Board s w N θ C) {n : ℕ},
      ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ),
        b.feedbackCost hk ≤ w.2.1.2.1/8 → b.Calibrated hk := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Room.calibration_budget W φ m B)
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (2560*R),
    small_cutoff W φ m B,Shot.calibration_safe W φ m J R hu hc] with N hn hl he hs
  intro hv A θ C w s b n ha hi hA hp ht hq k hk hf
  let p := s.scheduled b.fit b.small hk
  let h := b.room.self_of_nhds
  have hy := b.radius_upper hk
  have hh := hs hv ha hi hA b.room b.fit.high hy p h
  have hb := hU A (hn.trans b.fit.low) h (he b hp) _ p.bound hh
  have hcap := p.scalar_cap h hp.1 hr hl hq (zero_lt_one.trans b.fit.positive) ht hy
  have ht' : (h.contact p.bound p.arc).S ≤ 1 :=
    under (hy.trans (by linarith only [s.pos]))
  have hD := p.calibrated h ht' le_rfl hcap hf hb
  refine ⟨p.denominator_eq h ?_,hD⟩
  exact ((h.annular_weight (b.fit.positive.le.trans b.fit.low)).trans hD.1).trans
    (neg_le_abs _)

end Board
end Gauge
end Critical.Shield.Method.Vary
