import Critical.AnnulusSensorMeas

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


/-- Actual spatial potential along the extracted scalar white-noise coordinate. -/
structure Moves (s : Region μ Y N V) (v : Ω → E) (L : Ω → H →L[ℝ] E) (h : H) where
  line : s.α → ℝ → E
  ae : ∀ᵐ a ∂s.ν, ∀ᵐ t : ℝ, line a t = v (s.sample (a,t))
  lip : ∀ᵐ a ∂s.ν, ∃ K : ℝ≥0, LipschitzWith K (line a)
  partialD : ∀ᵐ a ∂s.ν, ∀ᵐ t : ℝ, HasDerivAt (line a) (L (s.sample (a,t)) h) t

theorem Moves.shift (l : s.Moves v L h) (c : Sensor v B d) :
    Nonempty (s.Shift B (fun z => (d z).comp (L z)) h) := by
  obtain ⟨K,f,hf,he⟩ := c.representative
  have hh (z) : f (v z) = B z :=
    (he (mem_range_self _)).symm.trans (c.actual z)
  refine ⟨⟨fun a => f ∘ l.line a,?_,?_,?_,?_⟩⟩
  · filter_upwards [l.ae] with a ha
    rw [ae_iff]
    apply gaussianReal_absolutelyContinuous 0 one_ne_zero
    apply ae_iff.mp
    filter_upwards [ha] with t ht
    rw [Function.comp_apply,ht,hh]
  · obtain ⟨M,hM⟩ := c.bound
    filter_upwards [l.ae,l.lip] with a ha hl
    have hc := (hf.continuous.comp hl.choose_spec.continuous).norm
    have hm : ∀ᵐ t : ℝ, ‖(f ∘ l.line a) t‖ ≤ M := by
      filter_upwards [ha] with t ht
      rw [Function.comp_apply,ht,hh]
      exact hM _
    exact ⟨M,fun t => (isClosed_le hc continuous_const).closure_subset_iff.mpr
      (Subset.refl _) (Measure.dense_of_ae hm t)⟩
  · filter_upwards [l.lip] with a ha
    exact ⟨_,hf.comp ha.choose_spec⟩
  filter_upwards [l.ae,l.lip,l.partialD] with a ha hl hd
  filter_upwards [ha,hd] with t ht ht'
  exact c.along hf he (z:=fun t => s.sample (a,t)) hl.choose_spec.continuous ha ht ht'

end Region
end Critical.Tangent
