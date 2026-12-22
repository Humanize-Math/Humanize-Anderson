import Critical.AnnulusFrozenList

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenWeightedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenWeightedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenWeightedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K : ℝ} {F : Tape → ℝ}

def weightSum (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) :=
  ∑ i ∈ s, ‖-d.weight i.1 i.2 / d.denom i.1‖

/-- Only the sum of absolute weights is charged. The retained set may
be restricted to a prescribed list of cells before the estimate. -/
theorem partial_motion {j : Fin (n+1) → Channel} (v : Raw.Readings j Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ i ∈ s, ∃ F : Tape → ℝ, RawMajor W ρ 128 F a b r ∧
      ∀ᵐ z ∂ν₀, ‖v.G i.1 t (Raw.full W j z)‖ ≤ ‖F (project W z)‖) :
    let m := v.motion W (d.stencil n)
    let c := weightSum d s
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀, ‖∑ i ∈ s, m.term t i z‖ ≤ Z (project W z) := by
  intro m c
  apply envelope_sum (p := 128) (a := pairFee K a) (b := pairFee K b)
    (r := pairLoss A K r) (by decide) s (fun i => ‖-d.weight i.1 i.2 / d.denom i.1‖)
    (m.term t) (fun _ _ => norm_nonneg _)
  intro i hi
  obtain ⟨F,hF,h⟩ := hv i hi
  exact hF.term v d (hs hi) t hk h

theorem raw_motion {j : Fin (n+1) → Channel} (v : Raw.Readings j Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ i ∈ d.active, ∃ F : Tape → ℝ, RawMajor W ρ 128 F a b r ∧
      ∀ᵐ z ∂ν₀, ‖v.G i.1 t (Raw.full W j z)‖ ≤ ‖F (project W z)‖) :
    let m := v.motion W (d.stencil n)
    let c := weightSum d d.active
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀, ‖m.raw t z‖ ≤ Z (project W z) :=
  partial_motion v d d.active (Finset.Subset.refl _) t hk hv

end Pieces
end Critical.Tangent.Even
