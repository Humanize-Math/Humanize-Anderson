import Critical.TransitHeatPaid
import Critical.AnnulusResponseCost
import Critical.AnnulusBlockRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatOffsetsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)
open Tangent.Cylindrical Tangent.Cylindrical.Channel
open scoped ScoreNoise
namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The properties of an integrated annular response that enter the
localization estimate. Only its sandwiched operator is required to be
strongly measurable in the operator norm. -/
structure WindowResponse (h : s.Room w)
    (U : ℕ → (ℕ → Ω) → UnitTorusOperator) (off : ℕ → Prop) : Prop where
  size : ∀ l ≤ s.grid.k, Cost ν₀ (fun z => ‖U l z‖^2) (Real.exp (crudePrice m*A))
  measured : ∀ (i : ℕ) (hi : i+1 < s.grid.k) (a : ℝ)
      (X : Tangent.Match.Velocity MatrixData), X.1 = 1 →
      AEStronglyMeasurable ((s.full_trial hi).blockRow h a X (U i)) ((ν₀).restrict (h.safe i))
  carry : ∀ {i j : ℕ}, j ≤ s.grid.k → (∀ l ∈ Finset.Ico i j, off (l+1)) →
    ∀ v, Shot.Propagates h v U i j

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem offset_chain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
        {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}
        (e : Offsets W (h.channels j) b ρ A),
        WindowResponse h (h.jointResponse (coord (j+1)) b ρ) e.Inactive := by
  filter_upwards [offsets_cost W φ m B] with A ha
  intro s w j h hw hc Γ I _ ρ _ b e
  constructor
  · intro l hl
    have hh := ha h hc e l hl
    have hp : 0 ≤ crudePrice m := by
      have h₀ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
      linarith only [h₀,historyExponent_nonneg m]
    exact ⟨hh.1,hh.2.trans (le_self_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hp s.pos.le))
      (by decide))⟩
  · intro i hi a X hx
    have hl : i ≤ s.grid.k := (Nat.le_succ i).trans hi.le
    have hm := (s.full_trial hi).blockRow_response h hw hx (a:=a) (l:=i) hl e
    rwa [s.first_full hi] at hm
  intro i l hl he v
  exact h.propagates _ _ _ _ hw hl (fun k hk => (he k hk).average)

end Room


end Gauge
end Critical.Shield.Method.Vary
