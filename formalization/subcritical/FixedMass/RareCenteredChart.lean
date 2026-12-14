import FixedMass.RareCenteredResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The adjoint of zero extension is restriction to the centered torus
chart. It identifies all fixed Euclidean tests on growing tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareCenteredRepresentative (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) : Coordinates 4 :=
  fun i => (AddCircle.measurableEquivIco L (-L / 2) (x i) : ℝ)

theorem rareCenteredRepresentative_measurable (L : ℝ) [Fact (0 < L)] :
    Measurable (rareCenteredRepresentative L) :=
  measurable_pi_lambda _ fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L (-L / 2)).measurable.comp
      (measurable_pi_apply i))

theorem rareCenteredRepresentative_projection (L : ℝ) [Fact (0 < L)] {x : Coordinates 4}
    (hx : x ∈ centeredFundamentalCell4 L) : rareCenteredRepresentative L (torusProjection4 L x) = x := by
  funext i
  have hi := hx i (mem_univ i)
  let e := AddCircle.measurableEquivIco L (-L / 2)
  let y : Set.Ico (-L / 2 : ℝ) (-L / 2 + L) := ⟨x i, by
    change x i ∈ Set.Ico (-L / 2 : ℝ) (-L / 2 + L)
    rw [show -L / 2 + L = L / 2 by ring]
    exact hi⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

theorem rareCenteredRepresentative_measurePreserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (rareCenteredRepresentative L) (volume : Measure (PAMTorus L))
      (volume.restrict (centeredFundamentalCell4 L)) := by
  let μ : Measure (Coordinates 4) := volume.restrict (centeredFundamentalCell4 L)
  have hM := rareCenteredRepresentative_measurable L
  have hP := torusProjection4_centered_measurePreserving L
  refine ⟨hM,?_⟩
  change Measure.map (rareCenteredRepresentative L) (volume : Measure (PAMTorus L)) = μ
  rw [← hP.map_eq,Measure.map_map hM hP.measurable]
  have hAE : rareCenteredRepresentative L ∘ torusProjection4 L =ᵐ[μ] (id : Coordinates 4 → Coordinates 4) := by
    filter_upwards [ae_restrict_mem (centeredFundamentalCell4_measurable L)] with x hx
    exact rareCenteredRepresentative_projection L hx
  rw [Measure.map_congr hAE,Measure.map_id]

/-- Euclidean data restricted to the centered periodic chart. -/
def rareCenteredTorusRestriction (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) : TorusRealL2 L :=
  let h : MemLp (f ∘ rareCenteredRepresentative L) 2 (volume : Measure (PAMTorus L)) :=
    ((Lp.memLp f).restrict (s := centeredFundamentalCell4 L)).comp_measurePreserving
      (rareCenteredRepresentative_measurePreserving L)
  h.toLp (f ∘ rareCenteredRepresentative L)

theorem rareCenteredTorusRestriction_coe (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    ⇑(rareCenteredTorusRestriction L f) =ᵐ[(volume : Measure (PAMTorus L))]
      f ∘ rareCenteredRepresentative L := by
  unfold rareCenteredTorusRestriction
  exact MemLp.coeFn_toLp _

theorem centeredTorusL2Embedding_restriction_coe (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    ⇑(centeredTorusL2Embedding L (rareCenteredTorusRestriction L f)) =ᵐ[volume]
      (centeredFundamentalCell4 L).indicator f := by
  refine (centeredTorusL2Embedding_coe L (rareCenteredTorusRestriction L f)).trans ?_
  apply (ae_eq_restrict_iff_indicator_ae_eq (centeredFundamentalCell4_measurable L)).mp
  have hP := torusProjection4_centered_measurePreserving L
  filter_upwards [hP.quasiMeasurePreserving.ae (rareCenteredTorusRestriction_coe L f),
    ae_restrict_mem (centeredFundamentalCell4_measurable L)] with x h₁ h₂
  change rareCenteredTorusRestriction L f (torusProjection4 L x) = f x
  exact h₁.trans (congrArg f (rareCenteredRepresentative_projection L h₂))

theorem rareCenteredTorusRestriction_eq_adjoint (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    rareCenteredTorusRestriction L f = (centeredTorusL2Embedding L).toContinuousLinearMap.adjoint f := by
  let I := centeredTorusL2Embedding L
  let E := I.toContinuousLinearMap
  let g := rareCenteredTorusRestriction L f
  apply ext_inner_right ℝ
  intro u
  change ⟪g,u⟫_ℝ = ⟪E.adjoint f,u⟫_ℝ
  rw [← I.inner_map_map g u,E.adjoint_inner_left]
  change ⟪I g,I u⟫_ℝ = ⟪f,I u⟫_ℝ
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [centeredTorusL2Embedding_restriction_coe L f,centeredTorusL2Embedding_coe L u]
    with x h₁ h₂
  change ⟪I g x,I u x⟫_ℝ = ⟪f x,I u x⟫_ℝ
  rw [h₁,h₂]
  by_cases hx : x ∈ centeredFundamentalCell4 L
  · rw [indicator_of_mem hx]
  · rw [indicator_of_not_mem hx,indicator_of_not_mem hx,inner_zero_right,inner_zero_right]

theorem centeredTorusL2Embedding_adjoint_coe (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2) :
    let E := (centeredTorusL2Embedding L).toContinuousLinearMap
    ⇑(E (E.adjoint f)) =ᵐ[volume] (centeredFundamentalCell4 L).indicator f := by
  intro E
  rw [← rareCenteredTorusRestriction_eq_adjoint L f]
  exact centeredTorusL2Embedding_restriction_coe L f

theorem centeredTorusL2Embedding_restriction_eq_of_support (L : ℝ) [Fact (0 < L)] (f : EuclideanRealL2)
    (hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 L → f x = 0) :
    centeredTorusL2Embedding L (rareCenteredTorusRestriction L f) = f := by
  apply Lp.ext
  filter_upwards [centeredTorusL2Embedding_restriction_coe L f,hf] with x h₁ h₂
  rw [h₁]
  by_cases hx : x ∈ centeredFundamentalCell4 L
  · rw [indicator_of_mem hx]
  · rw [indicator_of_not_mem hx,h₂ hx]

theorem eventually_mem_centeredFundamentalCell4_of_tendsto
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (x : Coordinates 4) :
    ∀ᶠ n in atTop, x ∈ centeredFundamentalCell4 (L n) := by
  filter_upwards [(tendsto_atTop.1 hL) (2 * ‖x‖ + 1)] with n hn
  intro i _
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  exact ⟨by linarith only [hn,neg_abs_le (x i),hi],by linarith only [hn,le_abs_self (x i),hi]⟩

/-- Zero extensions of the restricted Euclidean data converge strongly
to the original datum as the period grows. -/
theorem tendsto_centeredTorusL2Embedding_restriction
    (L : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hL : Tendsto L atTop atTop)
    (f : EuclideanRealL2) :
    Tendsto (fun n => @centeredTorusL2Embedding (L n) (hL₀ n)
      (@rareCenteredTorusRestriction (L n) (hL₀ n) f)) atTop (𝓝 f) := by
  let R (n : ℕ) : EuclideanRealL2 := @centeredTorusL2Embedding (L n) (hL₀ n)
    (@rareCenteredTorusRestriction (L n) (hL₀ n) f)
  have hR (n : ℕ) : ⇑(R n) =ᵐ[(volume : Measure (Coordinates 4))]
      (centeredFundamentalCell4 (L n)).indicator f :=
    @centeredTorusL2Embedding_restriction_coe (L n) (hL₀ n) f
  let F (n : ℕ) (x : Coordinates 4) := ‖(R n - f) x‖ ^ 2
  have hF (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    ((Lp.stronglyMeasurable (R n - f)).norm.measurable.pow_const 2).aestronglyMeasurable
  have hA (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      F n x = ‖(centeredFundamentalCell4 (L n)).indicator f x - f x‖ ^ 2 := by
    filter_upwards [hR n,Lp.coeFn_sub (R n) f] with x hx₁ hx₂
    dsimp only [F]
    rw [hx₂,Pi.sub_apply,hx₁]
  have hBound (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖F n x‖ ≤ ‖f x‖ ^ 2 := by
    filter_upwards [hA n] with x hx
    rw [hx,Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h : x ∈ centeredFundamentalCell4 (L n)
    · rw [indicator_of_mem h,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
    · rw [indicator_of_not_mem h,zero_sub,norm_neg]
  have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hA] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_centeredFundamentalCell4_of_tendsto hL x] with n hn
    simp only [hx n,indicator_of_mem hn,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hInt : Integrable (fun x : Coordinates 4 => ‖f x‖ ^ 2) volume :=
    (Lp.memLp f).integrable_norm_pow (p := 2) (by decide)
  have hConv := tendsto_integral_of_dominated_convergence (fun x : Coordinates 4 => ‖f x‖ ^ 2)
    hF hInt hBound hPoint
  simp only [integral_zero] at hConv
  have hDist (n : ℕ) : dist (R n) f = Real.sqrt (∫ x, F n x) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (R n - f)), ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    rfl
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp hConv
  simpa only [Function.comp_def,Real.sqrt_zero,← hDist] using h

end FixedMass
