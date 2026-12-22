import Critical.AnnulusPropagate

/-! An annular motion supported in earlier noise layers has no source in later layers. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularStopsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000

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

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
    {π : ℕ → H →L[ℝ] RealTorusL2} {b : Tangent.Motion (ℕ→Ω) Γ I H}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Gauge.Room

def Stops (P : ProbabilityMeasure Ω) (π : ℕ → H →L[ℝ] RealTorusL2)
    (b : Tangent.Motion (ℕ→Ω) Γ I H) (ρ : Measure Γ) (i j : ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, ∀ᵐ z ∂(Seed.product P : Measure (ℕ → Ω)), ∀ᵐ t ∂ρ, ∀ p ∈ b.active t,
    π (l+1) (b.h t p.2) = 0 ∧ π (l+1) (b.primitive t p.1 z) = 0

variable {i j : ℕ}

theorem Stops.zero (h : Stops P π b ρ i j) (c : b.Charts ν₀ ρ) (l : ℕ)
    (hl : l ∈ Finset.Ico i j) : ∀ᵐ z ∂ν₀, π (l+1) (b.average ρ z)=0 := by
  filter_upwards [h l hl,(c.aggregate.integrable (by norm_num)).prod_right_ae] with z hz hi
  unfold Motion.average
  rw [← (π (l+1)).integral_comp_comm hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with t ht
  simp only [Motion.raw,map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := ht p hp
  simp only [Motion.term,map_smul,map_sub,h₁,h₂,smul_zero,sub_zero]

theorem Stops.propagates (e : Stops P π b ρ i j) (c : b.Charts ν₀ ρ)
    (h : s.Room w) (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) :
    Gauge.Shot.Propagates h v (h.jointResponse π b ρ) i j :=
  h.propagates π b ρ v hw hj (e.zero c)

end Gauge.Room
end Critical.Shield.Method.Vary

