import Critical.AnnulusProbes

/-! Rotational invariance for a pair of arbitrary smoothed Banach-valued white noises. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


def spinPair (u : ℝ) (p : E × E) : E × E :=
  (Real.cos u • p.1 - Real.sin u • p.2,Real.sin u • p.1 + Real.cos u • p.2)

omit [MeasurableSpace E] in
theorem spinPair_undo (u : ℝ) (p : E × E) : spinPair (-u) (spinPair u p) = p := by
  ext <;> simp only [spinPair,Real.cos_neg,Real.sin_neg,neg_smul]
  · calc
      _ = (Real.sin u^2+Real.cos u^2) • p.1 := by module
      _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
  · calc
      _ = (Real.sin u^2+Real.cos u^2) • p.2 := by module
      _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]

omit [MeasurableSpace E] in
theorem spinPair_cont : Continuous (fun p : (E × E) × ℝ => spinPair p.2 p.1) := by
  unfold spinPair
  fun_prop

theorem spinPair_size {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y : F) (u : ℝ) :
    ‖Real.cos u • x + Real.sin u • y‖^2 + ‖Real.cos u • y - Real.sin u • x‖^2 =
      ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm y x]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination (‖x‖^2+‖y‖^2) * Real.sin_sq_add_cos_sq u

private theorem weighted (f g : Lp ℝ 2 ξ) (a b : ℝ) (W : WhiteNoiseLaw ξ P) :
    ∀ᵐ z ∂P, W.evaluate (a • f+b • g) z = a * W.evaluate f z + b * W.evaluate g z := by
  have hh := W.ae_evaluate_finset_smul Finset.univ (![a,b]) (![f,g])
  simpa [Fin.sum_univ_two,eq_comm] using hh

variable [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [IsProbabilityMeasure P]

theorem rotation (hm : Measurable X)
    (hx : ∀ L : E →L[ℝ] ℝ, ∃ f, ∀ᵐ z ∂P, W.evaluate f z = L (X z)) (u : ℝ) :
    MeasurePreserving (spinPair u) ((P.map X).prod (P.map X)) ((P.map X).prod (P.map X)) := by
  haveI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map hm.aemeasurable
  have hs : Measurable (spinPair (E:=E) u) :=
    (spinPair_cont.comp (continuous_id.prodMk (continuous_const (y:=u)))).measurable
  refine ⟨hs,law_of_dual fun L => ?_⟩
  let l := L.comp (ContinuousLinearMap.inl ℝ E E)
  let r := L.comp (ContinuousLinearMap.inr ℝ E E)
  obtain ⟨x,hx'⟩ := hx l
  obtain ⟨y,hy'⟩ := hx r
  let f : PairedWhiteNoiseTest ξ := (WithLp.equiv 2 _).symm (x,y)
  let g : PairedWhiteNoiseTest ξ := (WithLp.equiv 2 _).symm
    (Real.cos u • x + Real.sin u • y,Real.cos u • y + (-Real.sin u) • x)
  have he : ‖g‖^2 = ‖f‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.cos u • x + Real.sin u • y‖^2 + ‖Real.cos u • y + (-Real.sin u) • x‖^2 =
      ‖x‖^2 + ‖y‖^2
    rw [neg_smul,← sub_eq_add_neg]
    exact spinPair_size x y u
  have hL (a b : E) : L (a,b) = l a + r b := by
    change L (a,b) = L (a,0) + L (0,b)
    rw [← map_add]
    simp
  have h₁ := weighted x y (Real.cos u) (Real.sin u) W
  have h₂ := weighted y x (Real.cos u) (-Real.sin u) W
  rw [Measure.map_map L.continuous.measurable hs,Measure.map_prod_map _ _ hm hm,
    Measure.map_map (L.continuous.measurable.comp hs) (hm.prodMap hm),
    Measure.map_map L.continuous.measurable (hm.prodMap hm)]
  refine Eq.trans ?_ ((pairedWhiteNoiseEvaluate_gaussianLaw W W g).trans ?_)
  · apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((hx'.and hy').and h₁),
      Measure.quasiMeasurePreserving_snd.ae ((hx'.and hy').and h₂)] with p hp hq
    change L (spinPair u (X p.1,X p.2)) = W.evaluate
      (Real.cos u • x + Real.sin u • y) p.1 +
      W.evaluate (Real.cos u • y + (-Real.sin u) • x) p.2
    rw [hp.2,hq.2,hp.1.1,hp.1.2,hq.1.1,hq.1.2]
    simp only [spinPair,hL,map_add,map_sub,map_smul,smul_eq_mul]
    ring
  rw [he,← pairedWhiteNoiseEvaluate_gaussianLaw W W f]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx',
    Measure.quasiMeasurePreserving_snd.ae hy'] with p hp hq
  change W.evaluate x p.1 + W.evaluate y p.2 = L (X p.1,X p.2)
  rw [hp,hq,hL]

end Critical.Tangent.Cylindrical

