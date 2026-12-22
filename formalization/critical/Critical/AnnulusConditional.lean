import Critical.AnnulusContract

/-! Simultaneous conditional centering by resampling the exterior. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]


variable [CompleteSpace H] {d : Gauss P H} {I : H →L[ℝ] B} {a : H}
  {T : Ω → B} {k : Lp ℝ 2 ξ →ₗᵢ[ℝ] H}


variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [IsProbabilityMeasure P] 
    {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    (W' : WhiteNoiseLaw ξ Q) 



namespace Conditional

def center (P : Measure Ω) (T X : Ω → E) (F : E → ℝ) (x : E) :=
  (∫ z, F (x+(T z-X z)) ∂P) - ∫ z, F (T z) ∂P

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem moving {Γ : Type} [MeasurableSpace Γ] {V : Γ → Ω → E}
    (hv : ∃ U : Γ × Ω → E, Measurable U ∧ ∀ t, ∀ᵐ z ∂P, U (t,z) = V t z)
    {T : Ω → E} (ht : Measurable T) {F : Γ → E → ℝ} (hf : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (fun t => center P T (V t) (F t))) := by
  obtain ⟨U,hm,he⟩ := hv
  let G (q : (Γ × E) × Ω) := F q.1.1 (q.1.2 + (T q.2-U (q.1.1,q.2)))
  have hg : Measurable G :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add
      ((ht.comp measurable_snd).sub (hm.comp (measurable_fst.fst.prodMk measurable_snd)))))
  have hk : Measurable (fun q : (Γ × E) × Ω => F q.1.1 (T q.2)) :=
    hf.comp (measurable_fst.fst.prodMk (ht.comp measurable_snd))
  have hs : Measurable (fun p : Γ × E => (∫ z, G (p,z) ∂P) - ∫ z, F p.1 (T z) ∂P) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable.sub
      (hk.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable
  convert hs using 1
  funext p
  simp only [Function.uncurry,center]
  apply congrArg (· - ∫ z, F p.1 (T z) ∂P)
  apply integral_congr_ae
  filter_upwards [he p.1] with z hz
  simp only [G,hz]

variable {I : H →L[ℝ] E} {T : Ω → E} {F : E → ℝ}

theorem estimate (h : d.Test T I)
    (e : d.Test X ((I.comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint))
    (hf : Measurable F) (hi : Integrable (fun z => F (T z)^2) P) :
    let Y := fun z => center P T X F (X z)
    Integrable (fun z => Y z^2) P ∧ (∫ z, Y z ∂P) = 0 ∧
      (∫ z, Y z^2 ∂P) ≤ (∫ z, F (T z)^2 ∂P) := by
  let R (p : Ω × Ω) := X p.1 + (T p.2-X p.2)
  have hr : Measurable R := (e.measured.comp measurable_fst).add
    ((h.measured.sub e.measured).comp measurable_snd)
  have he : (P.prod P).map R = P.map T := h.replace_exterior e
  have hh (f : E → ℝ) (hm : Measurable f) :
      (∫ z, f (R z) ∂P.prod P) = (∫ z, f (T z) ∂P) := by
    rw [← integral_map hr.aemeasurable hm.aestronglyMeasurable,he,
      integral_map h.measured.aemeasurable hm.aestronglyMeasurable]
  have hs : Integrable (fun z => F (R z)^2) (P.prod P) := by
    have hu := (hf.pow_const 2).aestronglyMeasurable (μ:=P.map T)
    have ht := (integrable_map_measure hu h.measured.aemeasurable).mpr hi
    rw [← he] at ht
    exact (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hr.aemeasurable).mp ht
  have h₀ := recenter (F:=fun z => F (R z)) (hf.comp hr) hs
  rw [hh F hf,hh _ (hf.pow_const 2)] at h₀
  exact h₀

end Conditional
end Critical.Tangent.Cylindrical

