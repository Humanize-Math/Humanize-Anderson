import Critical.AnnulusConstantUse
import Critical.AnnulusRateCertified
import PaperAlignment.FractionSafe

/-! Fixed-fraction version of AnnulusConstantUse and AnnulusRateCertified.
The full-trajectory center condition is replaced by safety through exp(-A/100). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_annularConstantUseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem fraction_calibrate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hr : 0 ≤ R) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
    ∀ {A θ C : ℝ} {w : Input} {s : Gauge W φ m B A} (b : Board s w N θ C) {n : ℕ},
      s.FractionSafe w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ),
        b.feedbackCost hk ≤ w.2.1.2.1/8 → b.Calibrated hk := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Room.calibration_budget W φ m B)
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (2560*R),
    small_cutoff W φ m B,Shot.fraction_calibration W φ m J R hu hc] with N hn hl he hs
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
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fraction_annularRateCertifiedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem fraction_calibrated_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Covered W φ m B J R N →
    ∀ {A θ C : ℝ} {w : Input} {s : Gauge W φ m B A} (b : Board s w N θ C) {n : ℕ},
      s.FractionSafe w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ), b.Calibrated hk := by
  filter_upwards [Reset.availability W φ m hB d h₁ hT hh hδ hu hg,
    Shot.feedback_uniform W φ m hB d h₂ hT hh hδ hu hg,eventually_ge_atTop (0:ℝ)]
    with R he hf hr
  filter_upwards [he,hf] with J he hf
  obtain ⟨R₀,hR,hv⟩ := he
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hf R₀ hR hv)
  filter_upwards [fraction_calibrate W φ m J R hu hr h₃,small_cutoff W φ m B,eventually_ge_atTop U]
    with N hc he hn
  intro hv A θ C w s b n ha hi hA hp ht hq k hk
  exact hc hv b ha hi hA hp ht hq hk (hU A (hn.trans b.fit.low)
    (s.scheduled b.fit b.small hk) b.room.self_of_nhds hp (b.radius_upper hk) ht
      b.room (he b hp))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
