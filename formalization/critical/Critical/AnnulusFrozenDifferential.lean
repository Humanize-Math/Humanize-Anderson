import Critical.AnnulusFrozenSafe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenDifferentialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open Tangent RollingNoise.Six
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The good event is chosen before the approximating sequence. On it
the derivative is computed by the kinetic insertion alone at each step. -/
theorem frozenDifferential (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    {Z : (ℕ → Ω) → Scales A} (hc : Coupled φ (Seed.copy W 0) Z)
    (hj : j ≤ s.grid.k) {a b : ℕ → Input} {θ : ℕ → ℝ}
    (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n)) (ch : Chord θ a b w v) :
    ∀ᵐ z ∂(ν₀).restrict (h.frozenSafe j),
      Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
        (h.frozenV j z) (h.frozenJet v Z j z) := by
  filter_upwards [ae_restrict_mem (h.frozenSafe_meas hj),
    ae_restrict_of_ae (h.raw_chord hc ha hb ch),
    ae_restrict_of_ae (continuous_seq (Nat.zero_le _) hw ch.fst),
    ae_restrict_of_ae (continuous_seq (Nat.zero_le _) hw ch.snd)] with z hz hs h₁ h₂
  have he := h.frozenSafe_good hz
  exact h.frozen_velocity_chord z ha hb ch ⟨ch.ne,h₁,h₂,h.initial_chord ha hb ch he.1 hs⟩ hj he.2

end Gauge.Room
end Critical.Shield.Method.Vary

