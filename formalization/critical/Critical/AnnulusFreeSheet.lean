import Critical.AnnulusFreePointReadings
import Critical.AnnulusFreeLongRange
import Critical.AnnulusFreeTwinRows

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketSheetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketSheetVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type} {l : ℕ}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)


variable {r : Regions UnitTorus μ} {H₀ s : Set Ω} {v : View n N θ}
    {w W c : ℝ} {F U : Ω → K} {Y : Ω → Directions l}





variable {cap : ℝ}


structure SheetReadings (r : Regions UnitTorus μ) (x : UnitTorus)
    (M g H : ℝ) (v : View n N θ)
    (V : Cell n → Ω → ℝ)
    (F : Ω → K) (D : Ω → (Directions l) →L[ℝ] K) (s : Set Ω)
    (G T : Ω → K) (Y : Ω → Directions l) : Prop where
  patches : TwinBudget r x (fun i z => V i z - v.raw x (T z) i)
    (fun j z => v.raw x (G z) j) ((g*H/N^6)/4)
  remote : v.LongRange (μ.restrict s) (fun z => F z + D z (Y z)) M H

end Critical.Tangent.FreeSum
