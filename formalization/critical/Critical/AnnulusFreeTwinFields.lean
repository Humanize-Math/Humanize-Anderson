import Critical.AnnulusFreeTwinDormant
import Critical.AnnulusFreeTwinEntry






noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketEvidenceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketEvidenceVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)


variable {r : Regions UnitTorus μ} {H₀ s : Set Ω} {v : View n N θ}
    {w W c : ℝ} {F U : Ω → K} {Y : Ω → Directions l}





variable {B : ℝ}


/-- Only the centered, unmarked measurements need to be supplied at this stage. -/
def Fields (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ)
    (s : Set Ω) (v : View n N θ) (ℓ ε : ℝ) (F : Ω → K) : Prop :=
  ∀ t ∈ closure (patch (1/(n:ℝ)) ℓ 0), ∃ L : Cell n → Ω → ℝ,
    Row r.completed x w B L ∧ ∀ i, Bill (μ.restrict s) (fun z =>
      v.pointForm ℓ x i t (F z) - L i z) (ε/2/8)

omit [NeZero n] [IsProbabilityMeasure μ] in
theorem Fields.lift (h : Fields r x w B s v ℓ ε F)
    (hU : ∀ t ∈ closure (patch (1/(n:ℝ)) ℓ 0),
      ∃ G : Cell n → Ω → (Directions l) →L[ℝ] ℝ, ∀ i, Bill (μ.restrict s) (fun z =>
        v.pointForm ℓ x i t (U z) - Response.focused μ r H₀ x w c G i z (Y z)) (ε/2/8)) :
    PointChecks r x w B H₀ s v ℓ c ε F U Y := by
  intro t ht
  obtain ⟨L,hL,hF⟩ := h t ht
  obtain ⟨G,hG⟩ := hU t ht
  exact ⟨⟨L,G,hL⟩,fun i => ⟨hF i,hG i⟩⟩

end Critical.Tangent.FreeSum
