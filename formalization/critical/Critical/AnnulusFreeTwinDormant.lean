import Critical.AnnulusFreeSamplePoints
import Critical.AnnulusFreeTwinLarge
import Critical.AnnulusFreeBalanced



noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketDormantInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketDormantVolume :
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

private theorem freeze_transfer {E E' Φ : Ω → ℝ} {ν : Measure Ω}
    (h : Bill ν (fun z => Φ z-E z) (ε/2/8)) (hp : 0 ≤ ε)
    (hu : Measurable E') (hv : Measurable E) (hh : E =ᵐ[ν] E') :
    Bill ν (fun z => Φ z-E' z) (ε/8) := by
  refine ⟨by positivity,?_,?_⟩
  · have hs := (h.meas.add hv).sub hu
    simpa only [sub_add_cancel] using hs
  have ha : (fun z => Φ z-E' z) =ᵐ[ν] (fun z => Φ z-E z) := by
    filter_upwards [hh] with z hz
    rw [hz]
  rw [eLpNorm_congr_ae ha]
  exact h.bound.trans (ENNReal.ofReal_le_ofReal (by linarith))

omit [NeZero n] [IsProbabilityMeasure μ] in
theorem PointChecks.dormant
    (p : PointChecks r x w B H₀ s v ℓ c ε F U Y)
    (hn : (0:ℝ) < n) (hℓ : 0 < ℓ) (hB : B ≤ 0) (hp : 0 ≤ ε)
    (hH : MeasurableSet H₀) (hY : StronglyMeasurable Y) (hz : Y =ᵐ[μ] 0)
    (hr : ∀ V, r.info V ≤ (inferInstance : MeasurableSpace Ω)) :
    LocalSamples r x w B H₀ s v ℓ c ε F U Y := by
  have h₀ : (0:UnitTorus × UnitTorus) ∈ (patch (1/(n:ℝ)) ℓ 0) := by
    change dist (0:UnitTorus) 0 < (1/(n:ℝ))/2 ∧ dist (0:UnitTorus) 0 ≤ ℓ*(1/(n:ℝ))
    rw [dist_self]
    exact ⟨by positivity,by positivity⟩
  obtain ⟨a,_⟩ := p 0 (subset_closure h₀)
  intro t
  refine ⟨a,Filter.Eventually.of_forall ?_⟩
  intro u hu i
  obtain ⟨b,hb⟩ := p u (subset_closure hu)
  have he (k : Packet r x w B n l) : k.field i =ᵐ[μ.restrict s] 0 := by
    have H := k.price
    have hf' : Bill μ (k.field i) B :=
      ⟨H.nn,H.centered.measured i,
        (ENNReal.le_ofReal_iff_toReal_le (H.centered.mem i).2.ne H.nn).mpr (H.centered.bound i)⟩
    exact ae_restrict_of_ae (hf'.mono hB).vanish
  have hf (k : Packet r x w B n l) :
      Measurable (fun z => Response.focused μ r H₀ x w c k.source i z (Y z)) :=
    beam_link (aperture_local hH (hr _)) hY
  refine ⟨freeze_transfer (hb i).1 hp (a.price.centered.measured i)
    (b.price.centered.measured i) ((he b).trans (he a).symm),
    freeze_transfer (hb i).2 hp (hf a) (hf b) ?_⟩
  filter_upwards [ae_restrict_of_ae hz] with z h
  simp only [h,Pi.zero_apply,map_zero]

end Critical.Tangent.FreeSum
