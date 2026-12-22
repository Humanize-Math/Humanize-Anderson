import Critical.TransitArcGreenMask
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenQuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Even.Pieces Alarm.OffBall.Collar
open Metric
variable {ρ r : ℝ} {y : UnitTorus}
local notation "pair₀" => ((ℕ → Ω) × (ℕ → Ω))

variable (h : s.Room w)
local notation "tape₀" => m.restoredTape W φ h.data.i s.grid j
local notation "rj" => Real.sqrt (s.grid.t (j+1))
local notation "n₀" => (⌊A⌋₊:ℝ)

variable {k n : ℕ}

def hiddenRadius (j : ℕ) (ρ : ℝ) :=
  ρ + m.padding φ h.data.i s.grid j + m.cost s.grid (n₀) (j+1)

omit [Nonempty Ω] in
theorem mask_equal_or_near (hk : k ≤ s.grid.k) (y : UnitTorus) (ρ : ℝ)
    (R : ℕ → ℝ) (hr : ∀ j < k, h.hiddenRadius j ρ < R j)
    (hb : ∀ j < k, R j ≤ A^2*Real.sqrt (s.grid.t k)) (n : ℕ) :
    ∀ᵐ z ∂Board.insideRefresh W y ρ, h.Quiet k n y z.1 → h.Quiet k n y z.2 →
      ∀ j < k, (s.grid.t k ≤ A^n*s.grid.t (j+1) → h.mask j z.1 = h.mask j z.2) ∧
        ∀ x : UnitTorus, R j ≤ dist x y → h.mask j z.1 x = h.mask j z.2 x := by
  have ha : ∀ᵐ z ∂Board.insideRefresh W y ρ, ∀ j ∈ Set.Iio k, ∀ x : UnitTorus, R j ≤ dist x y → h.mask j z.1 x = h.mask j z.2 x := by
    rw [ae_ball_iff (Set.finite_Iio k).countable]
    intro j hj
    exact h.exterior_mask (y:=y) (ρ:=ρ) (j:=j) (lt_of_lt_of_le (show j < k from hj) hk) (hr j hj)
  filter_upwards [ha] with z hz h₁ h₂ j hj
  refine ⟨?_,hz j hj⟩
  intro ht
  ext x
  rcases le_total (R j) (dist x y) with hd|hd
  · exact hz j hj x hd
  have hv := (hd.trans (hb j hj)).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ Real.sqrt (s.grid.t (j+1))/10))
  exact (h₁ j hj ht x hv).trans (h₂ j hj ht x hv).symm

end Room
end Gauge
end Critical.Shield.Method.Vary
