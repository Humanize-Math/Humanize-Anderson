import FixedMass.RarePeriodicHeatTailL2
import FixedMass.RareEuclideanHeat
import FixedMass.RareHeatKernelLimit

/-! Strong convergence of the physical heat operators on the common
centered Euclidean space at every positive limiting time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

private theorem rareEuclideanHeatFn_eq_of_support {t : ℝ} (f : EuclideanRealL2)
    {E : Set (Coordinates 4)} (hE : MeasurableSet E)
    (hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ E → f y = 0) (x : Coordinates 4) :
    rareEuclideanHeatFn t f x = ∫ y in E, euclideanHeat4 t (x-y) * f y := by
  rw [rareEuclideanHeatFn,← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  by_cases h : y ∈ E
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    simp only [hy h,mul_zero]

theorem tendsto_rareL2_square_tail (f : EuclideanRealL2) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in (Metric.closedBall 0 (R + n))ᶜ, f x ^ (2 : ℕ)) atTop (𝓝 0) := by
  let S (n : ℕ) := (Metric.closedBall (0 : Coordinates 4) (R+n))ᶜ
  have hS (n : ℕ) : MeasurableSet (S n) := Metric.isClosed_closedBall.measurableSet.compl
  let F (x : Coordinates 4) := f x ^ (2 : ℕ)
  let G (n : ℕ) := (S n).indicator F
  have hG (n : ℕ) : AEStronglyMeasurable (G n) (volume : Measure (Coordinates 4)) :=
    (((Lp.stronglyMeasurable f).measurable.pow_const 2).indicator (hS n)).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖G n x‖ ≤ F x :=
    .of_forall fun x => by
      by_cases h : x ∈ S n
      · rw [show G n x = F x from indicator_of_mem h _,Real.norm_of_nonneg (sq_nonneg _)]
      · rw [show G n x = 0 from indicator_of_not_mem h _,norm_zero]
        exact sq_nonneg _
  have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => G n x) atTop (𝓝 0) :=
    .of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) (‖x‖ - R)] with n hn
      exact (indicator_of_not_mem (show x ∉ S n from by
        have hx : x ∈ Metric.closedBall (0 : Coordinates 4) (R+n) :=
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [hn])
        exact not_not.mpr hx) _).symm
  have h := tendsto_integral_of_dominated_convergence F hG (rareEuclideanL2_integrable_sq f) hBound hPoint
  simpa only [integral_zero,G,integral_indicator (hS _)] using h

private theorem rareL2NormSq_sub_of_ae {ν : Measure (Coordinates 4)} {a b : Coordinates 4 → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ‖ha.toLp a - hb.toLp b‖ ^ (2 : ℕ) = ∫ x, (a x-b x) ^ (2 : ℕ) ∂ν := by
  let w := ha.toLp a - hb.toLp b
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (ha.toLp a) (hb.toLp b),ha.coeFn_toLp,hb.coeFn_toLp] with x h₁ h₂ h₃
  change ⟪w x,w x⟫_ℝ = _
  rw [h₁,Pi.sub_apply,h₂,h₃,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem tendsto_rareCenteredHeat_strong_of_compact_weak
    (L s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 t))
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {R B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hu : ∀ n, ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ Metric.closedBall 0 R → u n y = 0)
    (hf : ∀ᵐ y ∂(volume : Measure (Coordinates 4)), y ∉ Metric.closedBall 0 R → f y = 0) :
    Tendsto (fun n => @centeredTorusOperator (L n) (hL₀ n)
      (@rareTorusRealHeat (L n) (hL₀ n) (s n) (hs₀ n).le) (u n)) atTop (𝓝 (rareEuclideanHeat ht f)) := by
  let g (n : ℕ) := @centeredTorusOperator (L n) (hL₀ n)
    (@rareTorusRealHeat (L n) (hL₀ n) (s n) (hs₀ n).le) (u n)
  let v := rareEuclideanHeat ht f
  let E := Metric.closedBall (0 : Coordinates 4) R
  have hE : IsCompact E := isCompact_closedBall _ _
  let F (n : ℕ) (x : Coordinates 4) := ((g n-v) x) ^ (2 : ℕ)
  have hF (n : ℕ) : Integrable (F n) := rareEuclideanL2_integrable_sq (g n-v)
  have hLocal (a : ℝ) :
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : Coordinates 4) (R+a), F n x) atTop (𝓝 0) := by
    let A := Metric.closedBall (0 : Coordinates 4) (R+a)
    have hA : IsCompact A := isCompact_closedBall _ _
    let q (n : ℕ) (x : Coordinates 4) := ∫ y in E, periodHeat4Real (L n) (s n) (x-y) * u n y
    let b (x : Coordinates 4) := ∫ y in E, euclideanHeat4 t (x-y) * f y
    obtain ⟨ha,hb,hConv⟩ := tendsto_rare_localHeat_strong L s (fun n => (hL₀ n).out) hs₀ ht hL hs
      E A hE hA u f hB hU hWeak
    change Tendsto (fun n => (ha n).toLp (q n)) atTop (𝓝 (hb.toLp b)) at hConv
    have hConv' : Tendsto (fun n => ‖(ha n).toLp (q n) - hb.toLp b‖ ^ (2 : ℕ)) atTop (𝓝 0) := by
      have hConst : Tendsto (fun _ : ℕ => hb.toLp b) atTop (𝓝 (hb.toLp b)) := tendsto_const_nhds
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((hConv.sub hConst).norm.pow 2)
    refine hConv'.congr' ?_
    filter_upwards [(tendsto_atTop.1 hL) (2 * max R (R+a) + 1)] with n hn
    letI : Fact (0 < L n) := hL₀ n
    let C := centeredFundamentalCell4 (L n)
    have hEC : E ⊆ C := closedBall_subset_centeredFundamentalCell4
      (by linarith only [hn,le_max_left R (R+a)])
    have hAC : A ⊆ C := closedBall_subset_centeredFundamentalCell4
      (by linarith only [hn,le_max_right R (R+a)])
    have hgn : ⇑(g n) =ᵐ[(volume : Measure (Coordinates 4))] C.indicator (q n) :=
      rareCenteredRealHeat_coe_of_compactSupport (hs₀ n) (u n) hE.measurableSet hEC (hu n)
    have hv : ⇑v =ᵐ[(volume : Measure (Coordinates 4))] b :=
      (rareEuclideanHeat_coe ht f).trans (.of_forall (rareEuclideanHeatFn_eq_of_support f hE.measurableSet hf))
    rw [rareL2NormSq_sub_of_ae]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (g n) v),ae_restrict_of_ae hgn,
      ae_restrict_of_ae hv,ae_restrict_mem hA.measurableSet] with x h₁ h₂ h₃ h₄
    change (q n x - b x) ^ (2 : ℕ) = ((g n-v) x) ^ (2 : ℕ)
    rw [h₁,Pi.sub_apply,h₂,h₃,indicator_of_mem (hAC h₄)]
  have hGaussian :
      Tendsto (fun a : ℕ => (4 * Real.exp (-((a : ℝ)^2) / (16*t))) * B ^ 2) atTop (𝓝 0) := by
    have hArg : Tendsto (fun x : ℝ => -x^2 / (16*t)) atTop atBot := by
      apply tendsto_atBot.2
      intro r
      filter_upwards [eventually_ge_atTop (max 1 (-(16*t)*r))] with x hx
      have hx₀ := (le_max_left _ _).trans hx
      have hx₁ := (le_max_right _ _).trans hx
      refine (div_le_iff₀ (by positivity : 0 < 16*t)).2 ?_
      nlinarith only [hx₀,hx₁,mul_nonneg (show 0 ≤ x from zero_le_one.trans hx₀) (sub_nonneg.mpr hx₀)]
    have h := Real.tendsto_exp_atBot.comp (hArg.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,mul_zero,zero_mul] using (h.const_mul (4 : ℝ)).mul_const (B ^ 2)
  have hTime : ∀ᶠ n in atTop, s n ≤ 2*t := by
    filter_upwards [(Metric.tendsto_nhds.mp hs) t ht] with n hn
    rw [Real.dist_eq,abs_lt] at hn
    linarith only [hn.2]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε₂ : 0 < ε^2 / 8 := by positivity
  have hG := (hGaussian.eventually (gt_mem_nhds hε₂)).and
    ((tendsto_rareL2_square_tail v R).eventually (gt_mem_nhds hε₂))
  obtain ⟨a,ha,ha'⟩ := hG.exists
  let A := Metric.closedBall (0 : Coordinates 4) (R+a)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hLarg : ∀ᶠ n in atTop, R < L n / 2 := by
    filter_upwards [(tendsto_atTop.1 hL) (2*R+1)] with n hn
    linarith only [hn]
  filter_upwards [hLarg,hTime,((hLocal a).eventually (gt_mem_nhds (show 0 < ε^2 / 2 by positivity)))]
    with n hn hsN hMain
  letI : Fact (0 < L n) := hL₀ n
  have hTail : (∫ x in Aᶜ, g n x ^ (2 : ℕ)) ≤
      (4 * Real.exp (-((a : ℝ)^2) / (16*t))) * B ^ 2 := by
    refine (rareCenteredRealHeat_tail_sq (L := L n) (hs₀ n) (Nat.cast_nonneg a) hn (u n) (hu n)).trans ?_
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hU n) 2) (sq_nonneg _) ?_
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (hs₀ n))
        (by linarith only [hsN]))
    · positivity
  have hBound : (∫ x in Aᶜ, F n x) ≤ 2 * (∫ x in Aᶜ, g n x ^ (2 : ℕ)) +
      2 * (∫ x in Aᶜ, v x ^ (2 : ℕ)) := by
    have hu := (rareEuclideanL2_integrable_sq (g n)).const_mul 2
    have hv := (rareEuclideanL2_integrable_sq v).const_mul 2
    rw [← integral_const_mul,← integral_const_mul,← integral_add hu.restrict hv.restrict]
    refine integral_mono_ae (hF n).restrict (hu.add hv).restrict ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (g n) v)] with x hx
    dsimp only [F]
    rw [hx,Pi.sub_apply]
    nlinarith only [sq_nonneg (g n x + v x)]
  have hNorm : ‖g n-v‖ ^ (2 : ℕ) = (∫ x in A, F n x) + (∫ x in Aᶜ, F n x) := by
    rw [← rareL2_integral_sq]
    exact (integral_add_compl hA (hF n)).symm
  rw [dist_eq_norm]
  have hNorm' : ‖g n-v‖ ^ (2 : ℕ) < ε ^ 2 := by
    rw [hNorm]
    change (∫ x in A, F n x) < ε ^ 2 / 2 at hMain
    change (4 * Real.exp (-((a : ℝ)^2) / (16*t))) * B ^ 2 < ε ^ 2 / 8 at ha
    change (∫ x in Aᶜ, v x ^ 2) < ε ^ 2 / 8 at ha'
    linarith only [hMain,hTail,hBound,ha,ha']
  exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hNorm'

theorem exists_rareL2_approx_compact (f : EuclideanRealL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : EuclideanRealL2) (R : ℝ), ‖g-f‖ < ε ∧
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ Metric.closedBall 0 R → g x = 0 := by
  let L (n : ℕ) : ℝ := n + 1
  have hL₀ (n : ℕ) : Fact (0 < L n) := ⟨by dsimp only [L]; positivity⟩
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) r] with n hn
    dsimp only [L]
    linarith only [hn]
  have h := tendsto_centeredTorusL2Embedding_restriction L hL₀ hL f
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp h) ε hε).exists
  letI : Fact (0 < L n) := hL₀ n
  let g := centeredTorusL2Embedding (L n) (rareCenteredTorusRestriction (L n) f)
  refine ⟨g,L n / 2,by simpa only [dist_eq_norm] using hn,?_⟩
  filter_upwards [centeredTorusL2Embedding_restriction_coe (L n) f] with x hx hxR
  have hxC : x ∉ centeredFundamentalCell4 (L n) := by
    intro hxC
    apply hxR
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ L n / 2 by positivity)).2
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by simpa only [neg_div] using (hxC i (mem_univ i)).1,(hxC i (mem_univ i)).2.le⟩
  rw [hx,indicator_of_not_mem hxC]

/-- Physical torus heat converges strongly after zero extension, including
positive heat times that vary along the expanding periods. -/
theorem tendsto_rareCenteredHeat_strong
    (L s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 t)) (f : EuclideanRealL2) :
    Tendsto (fun n => @centeredTorusOperator (L n) (hL₀ n)
      (@rareTorusRealHeat (L n) (hL₀ n) (s n) (hs₀ n).le) f) atTop (𝓝 (rareEuclideanHeat ht f)) := by
  let P (n : ℕ) := @centeredTorusOperator (L n) (hL₀ n)
    (@rareTorusRealHeat (L n) (hL₀ n) (s n) (hs₀ n).le)
  let H := rareEuclideanHeat ht
  have hP (n : ℕ) : ‖P n‖ ≤ 1 := by
    letI : Fact (0 < L n) := hL₀ n
    exact (centeredTorusOperator_norm_le _).trans (rareTorusRealHeat_norm_le (s n) (hs₀ n).le)
  have hH : ‖H‖ ≤ 1 := rareEuclideanHeat_norm_le ht
  change Tendsto (fun n => P n f) atTop (𝓝 (H f))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g,R,hg,hR⟩ := exists_rareL2_approx_compact f (show 0 < ε/3 by positivity)
  have h := (Metric.tendsto_nhds.mp (tendsto_rareCenteredHeat_strong_of_compact_weak L s hL₀ hs₀ ht hL hs
    (fun _ => g) g (norm_nonneg g) (fun _ => le_rfl) (fun _ => tendsto_const_nhds) (fun _ => hR) hR))
    (ε/3) (by positivity)
  filter_upwards [h] with n hn
  have h₁ : dist (P n f) (P n g) ≤ ‖g-f‖ := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact ((P n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hP n) (norm_nonneg (g-f))).trans_eq
      (one_mul _))
  have h₂ : dist (H g) (H f) ≤ ‖g-f‖ := by
    rw [dist_eq_norm,← map_sub]
    exact (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hH (norm_nonneg (g-f))).trans_eq
      (one_mul _))
  have hTri := dist_triangle (P n f) (P n g) (H f)
  have hTri' := dist_triangle (P n g) (H g) (H f)
  change dist (P n g) (H g) < ε/3 at hn
  linarith only [h₁,h₂,hTri,hTri',hn,hg]

end FixedMass
