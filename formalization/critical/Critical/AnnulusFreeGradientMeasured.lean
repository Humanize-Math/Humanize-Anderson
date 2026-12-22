import Critical.AnnulusFreeGradientDuration
import Critical.TangentDuoTurnLinear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientUniformPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Channel Shot
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2


open Board
variable {x : State} {k : ℕ} {t : ℝ} {κ C c : ℝ}

def RowMoments (h : s.Room w) (a : Contact (ℕ → Ω) β) (k n : ℕ) (κ r : ℝ)
    (z : ℕ → Ω) : Prop :=
  h.FullMoments k z κ (probeMoment A 1 n) ∧
  ∀ x, ScaledEighth (column a z (show 0 < a.S/16 by linarith only [a.positive]) x)
    x (4*κ) r (gradientSize A 1)

/-- The only random inputs here are ordinary solutions on the measured
scale and the earlier full solutions on the finite sensor list. -/
def TerminalMoments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop :=
  let c := frozenExponent q m.H K
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → k = s.grid.firstFace t → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*(plateDepth c).val)*A) ∧
          ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            h.RowMoments (h.contact hk ht) k n κ (Real.exp t) z

theorem terminal_fee (hA : 1 ≤ A) (hc : 0 ≤ c) :
    3*Real.exp (-(5*(plateDepth c).val)*A) + Real.exp (-(5*(plateDepth c).val)*A)
      ≤ Real.exp (-256*(2*(c*A))) := by
  have hh : 4 ≤ Real.exp (3*A) := by linarith only [hA,Real.add_one_le_exp (3*A)]
  have he : 256*(c+12) ≤ (plateDepth c).val := le_max_right _ _
  rw [← add_one_mul,show (3:ℝ)+1=4 by norm_num]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₀ := zero_le_one.trans hA
  linarith only [h₀,mul_le_mul_of_nonneg_right he h₀,mul_nonneg hc h₀]

end Room
end Gauge
end Critical.Shield.Method.Vary
