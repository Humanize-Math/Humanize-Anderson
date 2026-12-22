import Critical.AnnulusLinearity

noncomputable section
namespace Critical.Tangent.Cylindrical
open TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 230000



variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparableSpace F]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
  {ν : Measure E} [IsFiniteMeasure ν] {u v : E} {C : ℝ≥0} {f : E → F}


/-- Quasi-invariance, used only for one-dimensional translations. -/
def Allowed (ν : Measure E) (u : E) : Prop :=
  ∀ r : ℝ, Measure.QuasiMeasurePreserving (fun x => x + r • u) ν ν

omit [IsFiniteMeasure ν] [BorelSpace E] [SecondCountableTopology E] in
theorem Allowed.add (hu : Allowed ν u) (hv : Allowed ν v) : Allowed ν (u+v) := by
  intro r
  have he : (fun x => x + r • (u+v)) =
      (fun x => x + r • v) ∘ (fun x => x + r • u) := by
    funext x
    simp only [Function.comp_def,smul_add,add_assoc]
  rw [he]
  exact (hv r).comp (hu r)

omit [MeasurableSpace F] [BorelSpace F] [SeparableSpace F] in
theorem Allowed.direction (hu : Allowed ν u) (hf : LipschitzWith C f) :
    ∀ᵐ x ∂ν, HasLineDerivAt ℝ f (lineDeriv ℝ f x u) x u := by
  let g (x : E) (t : ℝ) := f (x+t • u)
  have hc : Continuous (Function.uncurry g) :=
    hf.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hm := measurableSet_of_differentiableAt_with_param ℝ hc
  have hh : ∀ᵐ x ∂ν, ∀ᵐ t : ℝ, DifferentiableAt ℝ (g x) t := by
    filter_upwards with x
    have hl : LipschitzWith ‖u‖₊ (fun t : ℝ => x+t • u) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,dist_eq_norm,coe_nnnorm,mul_comm]
    exact (hf.comp hl).ae_differentiableAt_real
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm hm).mp hh).exists
  filter_upwards [(hu (-t)).ae ht] with x hx
  have he : g x = (g (x+(-t) • u)) ∘ (fun r => t+r) := by
    funext r
    simp only [Function.comp_def,g,add_smul,neg_smul]
    congr 1
    abel
  have hd : DifferentiableAt ℝ (g x) 0 := by
    rw [he]
    exact DifferentiableAt.comp 0 (by simpa only [add_zero] using hx)
      (differentiableAt_const t |>.add (differentiableAt_id))
  exact hd.hasDerivAt

omit [SeparableSpace F] [SecondCountableTopology E] in
theorem measured (hf : LipschitzWith C f) (w : E) : Measurable (fun x => lineDeriv ℝ f x w) := by
  let g (x : E) (t : ℝ) := f (x+t • w)
  have hc : Continuous (Function.uncurry g) :=
    hf.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  exact (measurable_deriv_with_param hc).comp (measurable_id.prodMk measurable_const)

theorem Allowed.additivity (hu : Allowed ν u) (hv : Allowed ν v) (hf : LipschitzWith C f) :
    ∀ᵐ x ∂ν, lineDeriv ℝ f x u + lineDeriv ℝ f x v = lineDeriv ℝ f x (u+v) := by
  let P (x : E) := lineDeriv ℝ f x u + lineDeriv ℝ f x v = lineDeriv ℝ f x (u+v)
  have hm : MeasurableSet {p : E × ℝ | P (p.1-p.2 • v)} :=
    (measurableSet_eq_fun ((measured hf u).add (measured hf v)) (measured hf (u+v))).preimage
      (measurable_fst.sub (measurable_snd.smul_const v))
  have hg (w : E) (hw : Allowed ν w) : ∀ᵐ x ∂ν, ∀ᵐ s : ℝ,
      HasLineDerivAt ℝ f (lineDeriv ℝ f (x-s • v) w) (x-s • v) w := by
    let g (x : E) (r : ℝ) := f (x+r • w)
    have hc : Continuous (Function.uncurry g) :=
      hf.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
    have hj : MeasurableSet {p : E × ℝ | DifferentiableAt ℝ (g (p.1-p.2 • v)) 0} :=
      (measurableSet_of_differentiableAt_with_param ℝ hc).preimage
        ((measurable_fst.sub (measurable_snd.smul_const v)).prodMk measurable_const)
    have hd : ∀ᵐ x ∂ν, ∀ᵐ s : ℝ, DifferentiableAt ℝ (g (x-s • v)) 0 := by
      apply (Measure.ae_ae_comm hj).mpr
      filter_upwards with s
      filter_upwards [(hv (-s)).ae (hw.direction hf)] with x hx
      rw [neg_smul,← sub_eq_add_neg] at hx
      exact hx.differentiableAt
    exact hd.mono fun _ hx => hx.mono fun _ h => h.hasDerivAt
  have hh : ∀ᵐ x ∂ν, ∀ᵐ s : ℝ, P (x-s • v) := by
    filter_upwards [hg u hu,hg v hv,hg _ (hu.add hv)] with x ha hb hc
    filter_upwards [ha,hb,hc,line_sum f x u v] with s h₁ h₂ h₃ h
    exact h h₁ h₂ h₃
  obtain ⟨s,hs⟩ := ((Measure.ae_ae_comm hm).mp hh).exists
  filter_upwards [(hv s).ae hs] with x hx
  rwa [add_sub_cancel_right] at hx

end Critical.Tangent.Cylindrical
