import Critical.AnnulusStamp

/-! Localized pairs in the finite annular motion. Each pair uses a
single independent scalar Gaussian and a second independent copy of
the source region. Neither cutoff events nor their derivatives enter
the integration by parts. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

structure Region (μ : Measure Ω) (Y N : Ω → ℝ) (V : Ω → H) where
  α : Type
  X : Type
  Ξ : Type
  [ma : MeasurableSpace α]
  [mx : MeasurableSpace X]
  [mf : MeasurableSpace Ξ]
  ν : Measure α
  ρ : Measure X
  ξ : Measure Ξ
  [prob : IsProbabilityMeasure ν]
  [copy : IsProbabilityMeasure ρ]
  W : WhiteNoiseLaw ξ ρ
  sample : α × ℝ → Ω
  law : MeasurePreserving sample (ν.prod γ) μ
  y : α → ℝ
  measurable : Measurable y
  second : Integrable (fun a => y a ^ 2) ν
  centered : (∫ a, y a ∂ν) = 0
  disjoint : ∀ᵐ p ∂ν.prod γ, Y (sample p) = y p.1 ∧ N (sample p) = p.2
  r : Turn ν ρ
  fresh : r.Fresh y
  includeLocal : Lp ℝ 2 ξ →L[ℝ] H
  representation : ∀ᵐ p ∂ν.prod γ,
    V (sample p) = includeLocal (r.primitive (Turn.stamp W) y p.1)

namespace Region
attribute [instance] ma mx mf prob copy
variable (s : Region μ Y N V)

def rotate (B : Ω → ℝ) (D : Ω → H →L[ℝ] ℝ) : Prop :=
  ∀ᵐ t ∂γ, ∃ G : s.α × s.X → ℝ, Measurable G ∧
    Integrable (fun p => G p ^ 2) (s.ν.prod s.ρ) ∧
    s.r.Orbit (fun a => B (s.sample (a,t))) G ∧
    ∀ᵐ a ∂s.ν, ∀ᵐ x ∂s.ρ,
      s.W.evaluate (((D (s.sample (a,t))).comp s.includeLocal).adjoint 1) x = G (a,x)

theorem primitive (h : s.rotate B D) (hm : Measurable B) (hb : Integrable (fun z => B z ^ 2) μ) :
    ∀ᵐ t ∂γ, (∫ a, D (s.sample (a,t)) (V (s.sample (a,t))) ∂s.ν) =
      ∫ a, Y (s.sample (a,t)) * B (s.sample (a,t)) ∂s.ν := by
  have hi : Integrable (fun p => B (s.sample p) ^ 2) (s.ν.prod γ) :=
    (s.law.integrable_comp hb.aestronglyMeasurable).mpr hb
  filter_upwards [h,hi.prod_left_ae,Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (s.disjoint.and s.representation))] with t ht ht' hd
  obtain ⟨G,hG,hg,ho,hD⟩ := ht
  let d := fun a => (D (s.sample (a,t))).comp s.includeLocal
  have hh : ∀ᵐ a ∂s.ν, ∀ᵐ p ∂s.ρ.prod Turn.arc,
      Turn.stamp s.W ((d a).adjoint 1) p = G (a,p.1) := by
    filter_upwards [hD] with a ha
    refine (Turn.stamp_eval s.W ((d a).adjoint 1)).trans ?_
    exact (Measure.quasiMeasurePreserving_fst.ae ha)
  have he := s.r.identity (Turn.stamp s.W) d ho s.fresh s.measurable s.second s.centered
    (hm.comp (s.law.measurable.comp measurable_prodMk_right)) ht' hG hg hh
  refine Eq.trans ?_ (he.2.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hd] with a ha
    dsimp only [Prod.swap] at ha
    rw [ha.2]
    rfl
  · apply integral_congr_ae
    filter_upwards [hd] with a ha
    dsimp only [Prod.swap] at ha
    rw [ha.1.1]

end Region
end Critical.Tangent
