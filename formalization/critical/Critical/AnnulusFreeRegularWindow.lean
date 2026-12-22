import Critical.AnnulusFreeMaterialChecks
import Critical.AnnulusFreeSamplePoints

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketRateWindowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketRateWindowsVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type*} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)


variable {r : Regions UnitTorus μ} {H₀ s : Set Ω} {v : View n N θ}
    {w W c : ℝ} {F U : Ω → K} {Y : Ω → Directions l}
local notation "Q" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (Q)


omit [NeZero n] in
theorem View.measured_window (v : View n N θ) {F : Ω → K}
    (hF : StronglyMeasurable F) (x : UnitTorus) (i : Cell n) :
    Measurable (fun z : (S) × Ω => v.localValue x (F z.2) i z.1) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u:=fun u z => v.localValue x (F z) i u) (fun z => v.localValue_cont x (F z) i) ?_
  intro u
  have hc : Continuous (fun V => v.localValue x V i u) := by
    unfold View.localValue View.kernel physicalHeatSmoothedKernel
    fun_prop
  exact (hc.comp_stronglyMeasurable hF).measurable

end Critical.Tangent.FreeSum
