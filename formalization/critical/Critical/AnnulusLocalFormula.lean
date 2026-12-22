import Critical.AnnulusLocalLaw

/-! Mehler formula for a local primitive tested against a dual vector.
The fresh noise is evaluated on another copy of the original probability space. -/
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



omit [CompleteSpace E] in
theorem FreshNoise.test_formula {μ : Measure E} [IsProbabilityMeasure μ]
    (r : FreshNoise ξ μ J) {g : E → ℝ} (hg : Measurable g)
    (hi : Integrable (fun z => g z^2) μ) (L : Lp ℝ 2 ξ →L[ℝ] ℝ) :
    ∀ᵐ x ∂μ, L (r.potential g x) = ∫ p,
      g (spinPair (-p.2) (x,p.1.1)).1 * r.W.evaluate (L.adjoint 1) p.1 ∂(μ.prod coin).prod Turn.arc := by
  let t := swirlTurn coin μ r.rotate
  have hh : MeasurePreserving Prod.snd (coin.prod μ) μ :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have hm := t.section_mem (hg.comp measurable_snd)
    ((hh.integrable_comp hi.aestronglyMeasurable).mpr hi)
  have he := Measure.ae_ae_of_ae_prod hm
  obtain ⟨a,ha⟩ := he.exists
  filter_upwards [ha] with x hx
  have hv : MemLp (t.pull (fun z => g z.2) (0,x)) 2 ((μ.prod coin).prod Turn.arc) := hx
  exact t.dual (Turn.stamp r.W) (fun _ => L)
    (G:=fun q => r.W.evaluate (L.adjoint 1) q.2) hv (Turn.stamp_eval r.W _)

theorem FreshNoise.test_original [IsProbabilityMeasure (P.map X)]
    (r : FreshNoise ξ (P.map X) J)
    (hx : d.Test X (J.comp k.toContinuousLinearMap.adjoint)) {g : E → ℝ}
    (hg : Measurable g) (hi : Integrable (fun z => g z^2) (P.map X))
    (L : Lp ℝ 2 ξ →L[ℝ] ℝ) :
    ∀ᵐ z ∂P, L (r.potential g (X z)) = ∫ p,
      g (spinPair (-p.2) (X z,X p.1)).1 * d.read (k (L.adjoint 1)) p.1 ∂P.prod Turn.arc := by
  let v := L.adjoint 1
  let T (u : E × ℝ) := (u.1,r.W.evaluate v u)
  let S (w : Ω) := (X w,d.read (k v) w)
  have hT : Measurable T := measurable_fst.prodMk (r.W.measurable_evaluate v)
  have hS : Measurable S := hx.measured.prodMk (d.measurable _)
  have he : (((P.map X).prod coin).prod Turn.arc).map (Prod.map T id) =
      (P.prod Turn.arc).map (Prod.map S id) := by
    rw [← Measure.map_prod_map _ _ hT measurable_id,← Measure.map_prod_map _ _ hS measurable_id]
    exact congrArg (fun m => m.prod (Turn.arc.map id)) (r.local_law hx v)
  have hm : MeasurePreserving X P (P.map X) := ⟨hx.measured,rfl⟩
  filter_upwards [hm.quasiMeasurePreserving.ae (r.test_formula hg hi L)] with z hz
  rw [hz]
  let F (u : (E × ℝ) × ℝ) := g (spinPair (-u.2) (X z,u.1.1)).1 * u.1.2
  have hf : Measurable F := (hg.comp ((spinPair_cont.measurable.comp
    ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_snd.neg)).fst)).mul
      measurable_fst.snd
  exact ((integral_map (hT.prodMap measurable_id).aemeasurable hf.aestronglyMeasurable).symm.trans
    ((congrArg (fun m => ∫ y, F y ∂m) he).trans
      (integral_map (hS.prodMap measurable_id).aemeasurable hf.aestronglyMeasurable)))

end Critical.Tangent.Cylindrical

