import PaperAlignment.PowerRealAverage
import Critical.AnnulusEvenScan
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance realOrderScanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 120000

theorem Rebuild.real_moment {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → E} {F : Ω → ℝ} {M : ℝ} {p : ℝ}
    (b : Rebuild μ T) (h : Even.MomentBound μ p F M) :
    Even.MomentBound μ p (fun z => b.average F (T z)) M := by
  letI : IsProbabilityMeasure (μ.map T) := isProbabilityMeasure_map b.measured.aemeasurable
  exact ((h.lift b.restore b.law).avg).lift T ⟨b.measured,rfl⟩

private theorem realResampled {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → E} {F : E → ℝ} {M : ℝ} {p : ℝ}
    {R : Ω × Ω → E} (hr : Measurable R) (ht : Measurable T) (hf : Measurable F)
    (he : (μ.prod μ).map R = μ.map T)
    (h : Even.MomentBound μ p (fun z => F (T z)) M) :
    Even.MomentBound μ p (fun z => (∫ y, F (R (z,y)) ∂μ) - ∫ y, F (T y) ∂μ) (M+M) := by
  have hh : Even.MomentBound (μ.map T) p F M :=
    ⟨h.pos,hf.aestronglyMeasurable,
      (eLpNorm_map_measure hf.aestronglyMeasurable ht.aemeasurable).le.trans h.upper⟩
  exact ((hh.lift R ⟨hr,he⟩).avg).sub (.constant h.mean)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance realOrderScanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance realOrderScanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)

theorem conditional_real_moment (d : Stencil Γ I n A) (i : I) (t : Γ) {p : ℝ}
    {M : ℝ} (hb : Even.MomentBound ν₀ p (b.G i t) M) :
    Even.MomentBound ν₀ p (((b.readings W a).motion W d).localY t i) (M+M) := by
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
  have h : Even.MomentBound ν₀ p (fun z => v.G i t (T z)) M := (rebuild W a).real_moment hb
  have hc := realResampled hr h₁.measured hf he h
  have hm := (v.realize W d).local_test i t
  exact ⟨hc.pos,hc.measured.congr hm.symm,(eLpNorm_congr_ae hm).le.trans hc.upper⟩

end Scan
end Raw
end Critical.Tangent.Cylindrical


namespace Critical.Tangent.FreeSum
open MeasureTheory
theorem real_projected_average {Ω Γ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    {p : ℝ} {C : ℝ} (hC : 0 ≤ C)
    (F : Γ → Ω → H) (T : H →L[ℝ] H) (hF : StronglyMeasurable (Function.uncurry F))
    (hi : ∀ᵐ z ∂μ, Integrable (fun t => F t z) ρ)
    (hb : ∀ t, Even.MomentBound μ p (fun z => T (F t z)) C) :
    Even.MomentBound μ p (fun z => T (∫ t, F t z ∂ρ)) C := by
  let G (q : Ω × Γ) := T (F q.2 q.1)
  have hG : StronglyMeasurable G :=
    T.continuous.comp_stronglyMeasurable (hF.comp_measurable measurable_swap)
  have h := (Even.MomentBound.sections hC (ρ:=ρ) hG.aestronglyMeasurable hb).avg
  have he : (fun z => ∫ t, G (z,t) ∂ρ) =ᵐ[μ] (fun z => T (∫ t, F t z ∂ρ)) := by
    filter_upwards [hi] with z hz
    exact T.integral_comp_comm hz
  exact ⟨h.pos,h.measured.congr he,(eLpNorm_congr_ae he.symm).le.trans h.upper⟩

end Critical.Tangent.FreeSum


namespace Critical.Tangent.Even
open MeasureTheory
variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℝ} {f : α → H} {g : α → G} {B C : ℝ}

theorem Capped.real_safe_mean [IsProbabilityMeasure μ] [NormedSpace ℝ H] {S : Set α}
    (h : Capped μ 128 f B) (hs : MeasurableSet S) (he : MomentBound (μ.restrict S) p f C) :
    ‖∫ z, f z ∂μ‖ ≤ C + Real.sqrt (μ.real Sᶜ)*B := by
  by_cases hi : Integrable f μ
  · have hh := (he.indicator hs).mean
    rw [integral_indicator hs] at hh
    rw [←integral_add_compl hs hi]
    exact (norm_add_le _ _).trans (add_le_add hh ((h.bound hi.1).event_mean _))
  rw [integral_undef hi,norm_zero]
  exact add_nonneg he.pos (mul_nonneg (Real.sqrt_nonneg _) h.pos)

end Critical.Tangent.Even


end
