import Critical.AnnulusEvenPair
import Critical.AnnulusProjectScan

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularEvenScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 120000

theorem Rebuild.even {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → E} {F : Ω → ℝ} {M : ℝ} {p : ℕ}
    (b : Rebuild μ T) (hp : p ≠ 0) (h : Even.Bound μ p F M) :
    Even.Bound μ p (fun z => b.average F (T z)) M := by
  letI : IsProbabilityMeasure (μ.map T) := isProbabilityMeasure_map b.measured.aemeasurable
  exact ((h.lift b.restore b.law).avg hp).lift T ⟨b.measured,rfl⟩

private theorem resampled {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → E} {F : E → ℝ} {M : ℝ} {p : ℕ}
    {R : Ω × Ω → E} (hr : Measurable R) (ht : Measurable T) (hf : Measurable F)
    (he : (μ.prod μ).map R = μ.map T) (hp : p ≠ 0)
    (h : Even.Bound μ p (fun z => F (T z)) M) :
    Even.Bound μ p (fun z => (∫ y, F (R (z,y)) ∂μ) - ∫ y, F (T y) ∂μ) (M+M) := by
  have hh : Even.Bound (μ.map T) p F M :=
    ⟨h.pos,hf.aestronglyMeasurable,
      (eLpNorm_map_measure hf.aestronglyMeasurable ht.aemeasurable).le.trans h.upper⟩
  exact ((hh.lift R ⟨hr,he⟩).avg hp).sub (.constant (h.mean hp)) hp

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance annularEvenScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularEvenScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)

theorem conditional_even (d : Stencil Γ I n A) (i : I) (t : Γ) {p : ℕ} (hp : p ≠ 0)
    {M : ℝ} (hb : Even.Bound ν₀ p (b.G i t) M) :
    Even.Bound ν₀ p (((b.readings W a).motion W d).localY t i) (M+M) := by
  let X := Raw.localField W a (d.region i t)
  let T := full W a
  let R (p : (ℕ → Ω) × (ℕ → Ω)) := X p.1 + (T p.2 - X p.2)
  let v := b.readings W a
  have h₁ := full_test W a
  have h₂ := Raw.local_test W a (d.region i t)
  have hr : Measurable R := (h₂.measured.comp measurable_fst).add
      ((h₁.measured.sub h₂.measured).comp measurable_snd)
  have he : ((ν₀).prod (ν₀)).map R = (ν₀).map T := h₁.replace_exterior h₂
  have hf : Measurable (v.G i t) := (v.measured i).comp (measurable_const.prodMk measurable_id)
  have h : Even.Bound ν₀ p (fun z => v.G i t (T z)) M := (rebuild W a).even hp hb
  have hc := resampled hr h₁.measured hf he hp h
  have hm := (v.realize W d).local_test i t
  exact ⟨hc.pos,hc.measured.congr hm.symm,(eLpNorm_congr_ae hm).le.trans hc.upper⟩

end Scan
end Raw
end Critical.Tangent.Cylindrical
