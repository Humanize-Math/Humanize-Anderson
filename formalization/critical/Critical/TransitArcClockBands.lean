import Critical.TransitArcClockLow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcClockBandsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcClockBandsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}

variable {β : ℝ}

structure AngularBounds (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (N A B : ℝ) : Prop where
  positive : 0 ≤ A
  nonnegative : 0 ≤ B
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SignedJoined μ d t a P s (A/N) (B/N)
  lowMark : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (tangentEntry d t a P (line a s)) k| ≤ B
  second : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    Oscillation i j (shell μ (vector d t (line a s)) (vector d t (line a s)) i j) t A A ∨
    |cosine (mean μ (energy d t a s)) i j| ≤ ‖a‖*shellPrice A A
  marked : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Oscillation i j
    (shell μ (markedVector d t a P (line a s)) (vector d t (line a s)) i j) t B B ∨
    |cosine (mean μ (markedEnergy d t a P s)) i j| ≤ ‖a‖*(2*shellPrice B B)

theorem AngularBounds.bands (h : AngularBounds μ d t a P N A B)
    (hu : t ≤ 1) (hs : Safe d t a (t/(β/2))) (hb : 0 < β) (hn : 0 < N) :
    BandBounds μ d t a P N (max A (lowPrice β)) B := by
  have hh : A ≤ max A (lowPrice β) := le_max_left _ _
  have ht := hs.origin.positive
  refine ⟨h.positive.trans hh,h.nonnegative,hu,?_,?_,h.lowMark,?_,h.marked⟩
  · intro s hs'
    have h₀ := div_le_div_of_nonneg_right hh hn.le
    rcases h.joined s hs' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨fun k hk => (h₁ k hk).trans (mul_le_mul_of_nonneg_left h₀
        (by positivity)),h₂⟩
    exact Or.inr ⟨h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₀ (mul_nonneg jetPrice_nonneg (norm_nonneg _)))
      zero_le_two),h₂⟩
  · intro s hs' i j k hk
    exact (hk.mean_le hu (hs s (Ioo_subset_Icc_self hs')) hb).trans (le_max_right _ _)
  intro s hs' i j
  rcases h.second s hs' i j with ⟨h₁,h₂⟩|h₃
  · exact Or.inl ⟨fun k hk => (h₁ k hk).trans hh,fun k hk hk' =>
      (h₂ k hk hk').trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩
  exact Or.inr (h₃.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1024))
      (mul_le_mul_of_nonneg_left hh jetPrice_nonneg)) (norm_nonneg _)))

end Critical.LinearFlow.Meter
