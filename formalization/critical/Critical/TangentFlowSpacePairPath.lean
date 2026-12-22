import Critical.TangentFlowSpaceEarlier
import FixedMass.PhysicalInverseGaussian

/-! Simultaneous local Gaussian calculus on the two sides of an insertion. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace FixedMass
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 420000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Ω → E} {w : Ω → F}
    {L : Ω → H →L[ℝ] E} {M : Ω → H →L[ℝ] F} {s : Region μ Y N V}

namespace Region

def Moves.join (a : s.Moves v L h) (b : s.Moves w M h) :
    s.Moves (fun z => (v z,w z)) (fun z => (L z).prod (M z)) h where
  line x t := (a.line x t,b.line x t)
  ae := by
    filter_upwards [a.ae,b.ae] with x hx hy
    filter_upwards [hx,hy] with t ht hu
    rw [ht,hu]
  lip := by
    filter_upwards [a.lip,b.lip] with x hx hy
    obtain ⟨_,hk⟩ := hx
    obtain ⟨_,hl⟩ := hy
    exact ⟨_,hk.prodMk hl⟩
  partialD := by
    filter_upwards [a.partialD,b.partialD] with x hx hy
    filter_upwards [hx,hy] with t ht hu
    exact ht.prodMk hu

def Flow.join {t : ℝ} (a : s.Flow v L t) (b : s.Flow w M t) :
    s.Flow (fun z => (v z,w z)) (fun z => (L z).prod (M z)) t where
  ξ p := (a.ξ p,b.ξ p)
  measurable := a.measurable.prodMk b.measurable
  square := by
    refine (a.square.add b.square).mono'
      ((a.measurable.prodMk b.measurable).norm.pow _).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _),Prod.norm_def]
    rcases le_total ‖a.ξ p‖ ‖b.ξ p‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  gaussian := by
    filter_upwards [a.gaussian,b.gaussian] with x hx hy
    intro ℓ
    let l := ℓ.comp (ContinuousLinearMap.inl ℝ E F)
    let r := ℓ.comp (ContinuousLinearMap.inr ℝ E F)
    let z := s.sample (x,t)
    have hl (p : E × F) : ℓ p = l p.1 + r p.2 := by
      change ℓ p = ℓ (p.1,0) + ℓ (0,p.2)
      rw [← map_add]
      simp
    have he : (ℓ.comp ((L z).prod (M z))).comp s.includeLocal =
        (l.comp (L z)).comp s.includeLocal + (r.comp (M z)).comp s.includeLocal := by
      ext1 u
      exact hl _
    filter_upwards [hx l,hy r,whiteNoise_ae_evaluate_add s.W
      (((l.comp (L z)).comp s.includeLocal).adjoint 1)
      (((r.comp (M z)).comp s.includeLocal).adjoint 1)] with y h₁ h₂ h₃
    rw [he,map_add,ContinuousLinearMap.add_apply,hl]
    exact h₃.symm.trans (congrArg₂ (·+·) h₁ h₂)
  path := by
    filter_upwards [a.path,b.path] with p hp hq
    obtain ⟨f,h₀,h₁,hf,⟨_,h₂⟩,hd⟩ := hp
    obtain ⟨g,g₀,g₁,hg,⟨_,g₂⟩,gd⟩ := hq
    refine ⟨fun u => (f u,g u),congrArg₂ Prod.mk h₀ g₀,congrArg₂ Prod.mk h₁ g₁,
      hf.prodMk hg,⟨_,h₂.prodMk g₂⟩,?_⟩
    filter_upwards [hd,gd] with u hu hv
    exact ⟨congrArg₂ Prod.mk hu.1 hv.1,hu.2.prodMk hv.2⟩

end Region
end Critical.Tangent
