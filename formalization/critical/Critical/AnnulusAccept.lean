import Critical.AnnulusWindow
import Critical.AnnulusOffsets
import Critical.AnnulusStops

/-! Propagation and both terminal readings for a motion defined on the true noise tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise

theorem coord_small (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      h.data.i.ε * φ.radius < 1 / 2 → ∀ n : ℕ, ∀ j ≤ s.grid.k,
      (motionBudget s : ℝ) * ‖h.combined (coord n) j‖ ≤ (β/2)^2 * Shot.speed m A := by
  have hb := sq_pos_of_pos (half_pos q.beta)
  let R := sizeRate φ + sizeRate m.d.φ
  have hr : 0 ≤ R := add_nonneg (sizeRate_nn φ) (sizeRate_nn m.d.φ)
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (responseRate m * R / (β/2)^2)),
    channels_rate (W:=W) (B:=B) φ m] with A ha he hq
  intro s w h hc n j hj
  let π := coord n
  have hp := coord_le n
  have hu : ‖h.combined π j‖ ≤ R*Real.exp (6*A) :=
    h.combined_bound j π hp (mul_nonneg hr (Real.exp_pos _).le) (hq h hc j hj)
  refine (mul_le_mul (motion_rate s ha) hu (norm_nonneg (h.combined π j))
    (mul_nonneg (Real.exp_pos _).le (responseRate_nn m))).trans ?_
  calc
    _ = responseRate m * R * Real.exp (historyExponent m*A + 6*A) := by
      rw [Real.exp_add];ring
    _ ≤ Real.exp A * (β/2)^2 * Real.exp (historyExponent m*A + 6*A) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm _ ((β/2)^2),mul_assoc,← Real.exp_add,Shot.speed]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ha])) hb.le


variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]

local instance dual (n : ℕ) :
    SecondCountableTopology (Directions n →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ (Directions n)).symm.isometry.isEmbedding.secondCountableTopology

theorem of_offsets {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}
    (e : Offsets W (h.channels j) b ρ A) : Nonempty (h.Swirls (coord (j+1)) b ρ j) := by
  obtain ⟨c,hc,hv⟩ := e.pack
  exact ⟨c,hc,hv⟩

theorem offsets_good (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (h : s.Room w) (p : s.Shot y), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
        {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (s.grid.firstFace y+1))},
        Offsets W (h.channels (s.grid.firstFace y)) b ρ A →
        let U := h.jointResponse (coord (s.grid.firstFace y+1)) b ρ
        p.Transport h (U (s.grid.firstFace y)) ∧ p.FixedTransport h (U (s.grid.firstFace y)) := by
  filter_upwards [coord_small (W:=W) (B:=B) φ m] with A ha
  intro s w y h p hc Γ I _ ρ _ b e
  obtain ⟨r⟩ := h.of_offsets e
  exact r.transports p (ha h hc _)

end Room
end Gauge
end Critical.Shield.Method.Vary

