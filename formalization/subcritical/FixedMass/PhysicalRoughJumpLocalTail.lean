import FixedMass.PhysicalContinuationTails
import FixedMass.PhysicalRoughLocalAgreement
import FixedMass.CumulantJumpRate

/-! A partial screening update can change the local rough norm by more
than an exponentially small amount only near an activated candidate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem eventually_physicalInsertedRoughTail_le_of_pre
    {m δ α B c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hc : 0 < c) :
    ∃ A γ : ℝ, 0 ≤ A ∧ 0 < γ ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Bclamp ε r₀ : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀)
      (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius) (v θ z : ℝ),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ν := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
      let U₀ := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta → cutoffTime r₀ v = r^2 →
      ν {w | screeningEnergy m hm Q U₀ w 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ᵐ w ∂ν, physicalScreeningGapAt m hm hr δ (U₀.operator w)) →
      0 ≤ θ →
      physicalInsertedRoughTail P L m hm hα U q θ z ≤
        physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castSucc) v (z-A*Real.exp (-γ*L)) +
          Real.exp (-(c/2*L)) := by
  obtain ⟨A,γ,hA,hγ,hLocal⟩ := exists_physicalRoughKernelSupremum_local_agreement hm hδ hα
  refine ⟨A,γ,hA,hγ,?_⟩
  have hB₀ : 0 < B := (by norm_num : (0 : ℝ) < 16).trans_le hB
  filter_upwards [eventually_physicalJumpExceptionBound_le_exp hB₀ hc,
    eventually_ge_atTop (max 1 (64*Real.pi))] with L hRare' hL
  intro Ω _ P _ n φ W Bclamp ε r₀ hBclamp hε hr₀ strength counterterm q v θ z Q r hr U ν U₀
    hr₁ hπ hTime hWidth hSmall hΔ hv hRare hGap₀ hθ
  let μ := physicalScreeningProductLaw P L q
  let U₁ := physicalScreeningOnProduct m hm U q
  let f := Prod.fst ∘ (screeningLastView (Ω := Ω) (n := n))
  let pre := U₀.reindex f (measurable_fst.comp measurable_screeningLastView)
  let part := pre.subtractScaled (pre.subtractScaled U₁ 1) θ
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  letI : IsProbabilityMeasure ν := physicalScreeningProductLaw_isProbabilityMeasure P L (q ∘ Fin.castSucc)
  have hL₁ := (le_max_left _ _).trans hL
  let R := L*r
  have hR : r ≤ R/(64*Real.pi) := by
    rw [le_div_iff₀ (by positivity : 0 < 64*Real.pi),mul_comm r]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) hr.le
  have hRr : r/2 ≤ R := by
    dsimp only [R]
    nlinarith only [mul_le_mul_of_nonneg_right hL₁ hr.le,hr.le]
  obtain ⟨E,hE,hAgree,hProb⟩ := exists_physicalLastJump_local_exception φ W hm hBclamp hB hε
    strength counterterm L q (0 : UnitTorus) (ENNReal.ofReal (Real.exp (-(c*L)))) hWidth hSmall hΔ
    (by linarith only [hr₁]) hRr hRare
  have hPr : μ E ≤ ENNReal.ofReal (Real.exp (-(c/2*L))) := by
    have h : μ E ≤ ENNReal.ofReal (physicalJumpExceptionBound B L L (Real.exp (-(c*L)))) := by
      rw [show R / Q.radius = L from mul_div_cancel_right₀ L hr.ne'] at hProb
      unfold physicalJumpExceptionBound
      rw [ENNReal.ofReal_mul (show 0 ≤ (22*L)^4 by positivity),
        ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _),
        ENNReal.ofReal_mul (show 0 ≤ (2*(1+2*B))^4*L^2 by positivity)]
      exact hProb
    exact h.trans (ENNReal.ofReal_le_ofReal hRare')
  have hf : MeasurePreserving f μ ν := measurePreserving_screeningLastPrefixView P L q
  have hGapPre : ∀ᵐ w ∂μ, physicalScreeningGapAt m hm hr δ (pre.operator w) := by
    filter_upwards [hf.quasiMeasurePreserving.ae hGap₀] with w hw
    simpa only [pre,U₀.operator_reindex] using hw
  have hGapθ : ∀ᵐ w ∂μ, physicalScreeningGapAt m hm hr δ (part.operator w) := by
    filter_upwards [hGapPre] with w hw
    let candidate := Prod.snd ∘ (screeningLastView (Ω := Ω) (n := n))
    let hcand : Measurable candidate := measurable_snd.comp measurable_screeningLastView
    let inc := pre.incrementSection m hm Q candidate hcand
    have hPost : U₁.operator w = pre.operator w-inc.operator w := by
      change (physicalScreeningOnProduct m hm U q).operator w = _
      rw [physicalScreeningOnProduct_succ]
      exact pre.advance_operator m hm Q candidate hcand w
    have hGap := physicalScreeningGapAt_partial m hm Q pre candidate hcand w hθ hw
    change physicalScreeningGapAt m hm hr δ ((pre.subtractScaled (pre.subtractScaled U₁ 1) θ).operator w)
    rw [ScreeningPotentialSection.subtractScaled_operator,ScreeningPotentialSection.subtractScaled_operator,
      one_smul,hPost,sub_sub_cancel,← Complex.coe_smul]
    exact hGap
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let V w := effectivePotential K (part.operator w)
  let W₀ w := effectivePotential K (U₀.operator w)
  let e := A*Real.exp (-γ*L)
  have hOff : ∀ᵐ w ∂μ, w ∉ E → physicalRoughKernelSupremum ht r (V w-W₀ (f w)) 0 ≤ e := by
    filter_upwards [hGapPre,hGapθ] with w hw₀ hwθ hw
    have hSame : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∈ Metric.closedBall (0:UnitTorus) R →
        pre.value (w,y) = part.value (w,y) := by
      apply ae_of_all
      intro y hy
      have hAgree' : U₁.value (w,y) = pre.value (w,y) := by
        rw [show U₁.value (w,y) = pre.value (w,y) - physicalScreeningLastJump m hm U q w y from
          physicalScreeningOnProduct_value_eq_prefix_sub_lastJump m hm U q w y,
          hAgree w hw y hy,sub_zero]
      change pre.value (w,y) = pre.value (w,y) - θ*(pre.value (w,y)-1*U₁.value (w,y))
      rw [hAgree',one_mul,sub_self,mul_zero,sub_zero]
    have h := hLocal hr hr₁ hπ hTime hR part pre w w hwθ hw₀ 0 hSame
    rw [show R/r = L from mul_div_cancel_right₀ L hr.ne'] at h
    simpa only [V,W₀,pre,U₀.operator_reindex,K,ht,e] using h
  let F := (physicalRoughKernelGood ht r (z-e) W₀ 0)ᶜ
  let G := (physicalRoughKernelGood ht r z V 0)ᶜ
  have hF : MeasurableSet F := (measurableSet_physicalRoughKernelGood ht hr W₀
    (fun g ↦ (U₀.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) g).fst) 0).compl
  have hIncl : ∀ᵐ w ∂μ, w ∈ G → w ∈ f ⁻¹' F ∪ E := by
    filter_upwards [hOff] with w hw hBad
    by_cases hωE : w ∈ E
    · exact Or.inr hωE
    apply Or.inl
    change ¬ f w ∈ physicalRoughKernelGood ht r (z-e) W₀ 0
    intro hω₀
    apply hBad
    intro x hx y
    have hdiff := (physicalRoughKernelSupremum_le_iff ht hr (V w-W₀ (f w)) 0).1 (hw hωE) x hx y
    have hpre := hω₀ x hx y
    have hTriangle : physicalRoughKernelEnvelope ht r (V w) x y ≤
        physicalRoughKernelEnvelope ht r (V w-W₀ (f w)) x y +
        physicalRoughKernelEnvelope ht r (W₀ (f w)) x y := by
      unfold physicalRoughKernelEnvelope
      have hK : physicalHeatSmoothedKernel ht (V w) (x,y) =
          physicalHeatSmoothedKernel ht (V w-W₀ (f w)) (x,y) + physicalHeatSmoothedKernel ht (W₀ (f w)) (x,y) := by
        simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right,sub_add_cancel]
      rw [hK,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    linarith only [hTriangle,hdiff,hpre]
  have hF' : μ.real (f ⁻¹' F) = ν.real F := by
    unfold Measure.real
    rw [hf.measure_preimage hF.nullMeasurableSet]
  have hSameRadius : r₀*Real.exp v = r := by
    have h0 := mul_pos hr₀ (Real.exp_pos v)
    have hSq : (r₀*Real.exp v)^2 = r^2 := (cutoffTime_eq_logRadius_sq r₀ v).symm.trans hv
    exact le_antisymm ((sq_le_sq₀ h0.le hr.le).mp hSq.le) ((sq_le_sq₀ hr.le h0.le).mp hSq.ge)
  have hBefore : ν.real F = physicalOrdinaryRoughTail P L m hm hr₀ hα U
      (q ∘ Fin.castSucc) v (z-e) := by
    rw [physicalOrdinaryRoughTail_eq_at_cutoff]
    have hv₀ : 0 < r₀*Real.exp v := mul_pos hr₀ (Real.exp_pos v)
    have heq := physicalRoughKernelGood_effective_eq_of_radius_eq hm hα hv₀ hr hSameRadius U₀ (z-e)
    exact congrArg (fun S : Set (Ω × (Fin n → UnitTorusCandidate)) ↦ ν.real Sᶜ) heq.symm
  have hExc : μ.real E ≤ Real.exp (-(c/2*L)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hPr).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  change μ.real G ≤ _
  calc
    μ.real G ≤ μ.real (f ⁻¹' F ∪ E) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hIncl)
    _ ≤ μ.real (f ⁻¹' F) + μ.real E := measureReal_union_le _ _
    _ ≤ _ := by rw [hF',hBefore]; exact add_le_add_left hExc _

end FixedMass
