import Critical.AnnulusShift

noncomputable section
namespace Critical.Tangent
open Topology Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ω → E} {d : Ω → E →L[ℝ] ℝ}

variable {L : Ω → H →L[ℝ] E} {s : Region μ Y N V}
namespace Region


/-- Derivatives along rotations of a local block. The independent
innovation is E-valued after taking the derivative of the potential.
For each fixed scalar projection its law is realized by the same white
noise; the exceptional set is allowed to depend on that projection. -/
structure Flow (s : Region μ Y N V) (v : Ω → E) (L : Ω → H →L[ℝ] E) (t : ℝ) where
  ξ : s.α × s.X → E
  measurable : StronglyMeasurable ξ
  square : Integrable (fun p => ‖ξ p‖^2) (s.ν.prod s.ρ)
  gaussian : ∀ᵐ a ∂s.ν, ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ x ∂s.ρ,
    s.W.evaluate (((ℓ.comp (L (s.sample (a,t)))).comp s.includeLocal).adjoint 1) x = ℓ (ξ (a,x))
  path : ∀ᵐ p ∂s.ν.prod s.ρ, ∃ f : ℝ → E,
    f 0 = v (s.sample (p.1,t)) ∧ f Turn.stop = v (s.sample ((s.r.mix Turn.stop p).1,t)) ∧
    Continuous f ∧ (∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (Turn.stop+1))) ∧
    ∀ᵐ u : ℝ, f u = v (s.sample ((s.r.mix u p).1,t)) ∧
      HasDerivAt f (-ξ (s.r.mix u p)) u

namespace Flow
variable {t : ℝ} (l : s.Flow v L t)

def observed (d : Ω → E →L[ℝ] ℝ) (p : s.α × s.X) := d (s.sample (p.1,t)) (l.ξ p)

theorem measured (hd : StronglyMeasurable d) : Measurable (l.observed d) := by
  have hc : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.comp_stronglyMeasurable ((hd.comp_measurable
    (s.law.measurable.comp (measurable_fst.prodMk measurable_const))).prodMk l.measurable)).measurable

theorem finite (hd : StronglyMeasurable d) {K : ℝ} (hk : ∀ z, ‖d z‖ ≤ K) :
    Integrable (fun p => l.observed d p ^ 2) (s.ν.prod s.ρ) := by
  refine (l.square.const_mul (K^2)).mono' ((l.measured hd).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with p
  have he := ((d (s.sample (p.1,t))).le_opNorm (l.ξ p)).trans
    (mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _))
  rw [norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

theorem orbit (c : Sensor v B d) :
    s.r.Orbit (fun a => B (s.sample (a,t))) (l.observed d) := by
  obtain ⟨K,f,hf,he⟩ := c.representative
  have hh (z) : f (v z) = B z :=
    (he (mem_range_self _)).symm.trans (c.actual z)
  filter_upwards [l.path] with p hp
  obtain ⟨g,h₀,h₁,hg,⟨k,hk⟩,hd⟩ := hp
  refine ⟨f ∘ g,by rw [Function.comp_apply,h₀,hh],by rw [Function.comp_apply,h₁,hh],
    hf.continuous.comp hg,⟨_,hf.comp_lipschitzOnWith hk⟩,?_⟩
  let z := fun u => s.sample ((s.r.mix u p).1,t)
  have he' : ∀ᵐ u : ℝ, g u = v (z u) := hd.mono fun _ h => h.1
  filter_upwards [hd] with u hu
  have hr := c.along hf he hg he' hu.1 hu.2
  rw [map_neg] at hr
  exact hr

end Flow

theorem rotate_of_flow (c : Sensor v B d) (hv : StronglyMeasurable v) {K : ℝ}
    (hk : ∀ z, ‖d z‖ ≤ K)
    (h : ∀ᵐ t ∂γ, Nonempty (s.Flow v L t)) :
    s.rotate B (fun z => (d z).comp (L z)) := by
  filter_upwards [h] with t ht
  obtain ⟨l⟩ := ht
  exact ⟨l.observed d,l.measured (c.measured hv),l.finite (c.measured hv) hk,
    l.orbit c,l.gaussian.mono fun a ha => ha (d (s.sample (a,t)))⟩

end Region
end Critical.Tangent
