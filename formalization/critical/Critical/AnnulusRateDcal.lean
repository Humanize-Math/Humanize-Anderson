import Critical.AnnulusRateAsymptotic

/-! The constant Gaussian direction controls the denominator uniformly on the full iteration. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRateDcalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The measured denominator on the actual critical channel, including
the exponentially small relative error in the constant-shift identity. -/
theorem dcal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Covered W φ m B J R N →
    ∀ {A θ C : ℝ} {w : Input} {s : Gauge W φ m B A} (b : Board s w N θ C) {n : ℕ},
      ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ), b.Calibrated hk ∧
        let p := s.scheduled b.fit b.small hk
        let h := b.room.self_of_nhds
        let a := h.contact p.bound p.arc
        |p.denominator h / w.2.1.2.1 + a.responseEnergy (ν₀)| ≤
          Real.exp (-(β/16*N)) := by
  filter_upwards [Reset.availability W φ m hB d h₁ hT hh hδ hu hg,
    Shot.constant_asymptotic W φ m hB d h₂ hT hh hδ hu hg,
    calibrated_all W φ m hB d h₁ h₂ h₃ hT hh hδ hu hg]
    with R he hf hr
  filter_upwards [he,hf,hr] with J he hf hr
  obtain ⟨R₀,hR,hv⟩ := he
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hf R₀ hR hv)
  filter_upwards [hr,Shot.calibration_safe W φ m J R hu h₃,small_cutoff W φ m B,eventually_ge_atTop U]
    with N hc hs he hn
  intro hv A θ C w s b n ha hi hA hp ht hq k hk
  have hh₀ := hc hv b ha hi hA hp ht hq hk
  refine ⟨hh₀,?_⟩
  intro p h a
  have hh₁ := hs hv ha hi hA b.room b.fit.high (b.radius_upper hk) p h
  have hh₂ := hU A (hn.trans b.fit.low) p h hp (b.radius_upper hk) ht b.room (he b hp) hh₁
  have hh₃ : p.denominator h = p.calibration h := hh₀.1
  have hx := (Real.exp_pos _).trans_le (h.annular_coupling (b.fit.positive.le.trans b.fit.low))
  rw [hh₃,div_add' _ _ _ hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx]
  rw [mul_comm (a.responseEnergy (ν₀))]
  refine hh₂.trans ?_
  rw [mul_comm _ w.2.1.2.1]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left b.fit.low (div_nonneg q.beta.le (by norm_num))))) hx.le

end Board
end Gauge
end Critical.Shield.Method.Vary
