import Critical.TransitPadAverage
import Critical.AnnulusAtlasSilent

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance transitPadCoordinatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Channel Local
open Metric

namespace Pad

local instance TransitPadCoordinatesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance TransitPadCoordinatesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {m : ℕ} (h : m ≤ n)

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {Γ I : Type} [MeasurableSpace Γ] {A : ℝ}
  {a : Fin (n+1) → Channel} {b : Fin (m+1) → Channel}
local notation "up₀" => (Nat.succ_le_succ h)

theorem lift_coordinates (e : b = short up₀ a)
    (d : Raw.Readings b Γ I A) (g : GridPairs Γ I A) (ρ : Measure Γ)
    [IsProbabilityMeasure ρ] (hA : 1 ≤ A)
    (hs : ∀ p ∈ g.active, g.level p.1 < m+1) :
    ∃ d' : Raw.Readings a Γ I A, ∀ᵐ z ∂ν₀, ∀ i : ℕ,
      coord (n+1) i ((d'.motion W (g.stencil n)).average ρ z) =
        coord (m+1) i ((d.motion W (g.stencil m)).average ρ z) := by
  subst b
  let d' := increase h (a:=a) d
  refine ⟨d',ae_all_iff.mpr fun i => ?_⟩
  by_cases hi : i < m+1
  · have hj : i < n+1 := hi.trans_le up₀
    filter_upwards [average W h (a:=a) d g ρ hA] with z hz
    rw [← hz,coord,dif_pos hj,coord,dif_pos hi]
    rfl
  have hh : ∀ p ∈ g.active, g.level p.1 < i := fun p hp =>
    (hs p hp).trans_le (le_of_not_gt hi)
  filter_upwards [d'.silent W (ρ:=ρ) (g.stencil n) hA (g.after n i hh)] with z hz
  rw [hz,coord,dif_neg hi]
  rfl


end Pad
end Critical.Tangent.Cylindrical
