import Critical.AnnulusFreeRegularWindow

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketReadingsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketReadingsVolume :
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





variable {cap : ℝ}


structure PointReadings (r : Regions UnitTorus μ) (H₀ : Set Ω) (x : UnitTorus)
    (ℓ C R g ε cap H : ℝ) (v : View n N θ)
    (V : Cell n → Ω → ℝ) (P : Cell n → Ω → Directions l)
    (b : Cell n → Directions l) (source : Cell n → Ω → (Directions l) →L[ℝ] ℝ)
    (F : Ω → K) (D : Ω → (Directions l) →L[ℝ] K) (s : Set Ω)
    (G T : Ω → K) (Y : Ω → Directions l) : Prop where
  constant : Rectangle μ x (fun i j z =>
    Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source j z (b i) -
      v.raw x (D z (b i)) j) (g/N^6)
  paired : Rectangle μ x (fun i j z =>
    Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source j z (P i z) -
      v.raw x (D z (P i z)) j) ((g*H/N^6)/4)
  patches : PairTest r x (fun i z => V i z - v.raw x (T z) i)
    (fun j z => v.raw x (G z) j) ((g*H/N^6)/4)
  localized : (0 < ε → PointChecks r x (C*Real.log N/n) (allowance N θ*R/8) H₀ s v ℓ (cap/8*g) ε
    F (fun z => D z (Y z)) Y) ∧ (ε ≤ 0 → LocalSamples r x (C*Real.log N/n) (allowance N θ*R/8) H₀ s v ℓ (cap/8*g) ε
    F (fun z => D z (Y z)) Y)
  accrued : ∀ i, Bill (μ.restrict s) (fun z =>
    v.cellMean ℓ x (D z (Y z)) i - Response.focused μ r H₀ x (C*Real.log N/n) (cap/8*g) source i z (Y z)) (ε/8)
  remote : v.Exterior (μ.restrict s) (fun z => F z + D z (Y z)) ℓ ε

variable {hm : 4*L ≤ n} {Z : Cell n → Ω → ℝ} {b : Response μ n (Directions l)}
    {H : ℝ} {D : Ω → (Directions l) →L[ℝ] K}
    {G T : Ω → K} {source : Cell n → Ω → (Directions l) →L[ℝ] ℝ}


omit [IsProbabilityMeasure μ] in
theorem PointReadings.checked
    {V : Cell n → Ω → ℝ} {P : Cell n → Ω → Directions l} {h : Cell n → Directions l}
    (p : PointReadings r H₀ x ℓ C R g ε cap H v V P h source F D s G T Y)
    (hℓ : 0 < ℓ) (hF : StronglyMeasurable F)
    (hD : StronglyMeasurable (fun z => D z (Y z)))
    (hF' : MemLp F 128 (μ.restrict s))
    (hD' : MemLp (fun z => D z (Y z)) 128 μ) :
    CheckReadings r H₀ x ℓ C R g ε cap H v V P h source F D s G T Y := by
  have hm := v.measured_window hF x
  have hn := v.measured_window hD x
  refine ⟨p.constant,p.paired,p.patches,hm,hn,?_,p.accrued,p.remote⟩
  rcases lt_or_ge 0 ε with he|he
  · exact (p.localized.1 he).localSamples he hℓ hF'.2
      (hD'.mono_measure Measure.restrict_le_self).2 hm hn
  · exact p.localized.2 he

end Critical.Tangent.FreeSum
