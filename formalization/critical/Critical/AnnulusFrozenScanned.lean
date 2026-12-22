import Critical.AnnulusFrozenVisible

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
local instance annulusFrozenScannedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenScannedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenScannedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K : ℝ} {F : Tape → ℝ}

theorem scanned (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ i ∈ s, ∃ F : Tape → ℝ, RawMajor W ρ 128 F a b r ∧
      ∀ᵐ z ∂ν₀, ‖v.G i.1 t z‖ ≤ ‖F (project W z)‖) :
    let m := (v.readings W j).motion W (d.stencil n)
    let c := weightSum d s
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀, ‖∑ i ∈ s, m.term t i z‖ ≤ Z (project W z) := by
  intro m c

  apply partial_motion (v.readings W j) d s hs t hk
  intro i hi
  obtain ⟨F,hF,h⟩ := hv i hi
  have hm : Measurable (v.G i.1 t) := (v.measured i.1).comp (measurable_const.prodMk measurable_id)
  exact hF.visible j (Raw.Scan.rebuild W j) hm (v.bound i.1 t) h

end Pieces
end Critical.Tangent.Even
