import FixedMass.RareFormTruncation
import FixedMass.RareL2TestConvergence

/-! The truncated inequalities yield the form domain and the energy
inequality for the untruncated rare limiting solution. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

theorem integrable_rarePotential_sq_of_truncations
    (u : EuclideanRealL2) (B : Coordinates 4 → ℝ)
    (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x)) {C : ℝ}
    (hC : ∀ n : ℕ, (∫ x,B x*(u x*rareFormTruncate (n : ℝ) (u x))) ≤ C) :
    Integrable (fun x => B x*(u x)^2) := by
  let F (n : ℕ) (x : Coordinates 4) := B x*(u x*rareFormTruncate (n : ℝ) (u x))
  let G (x : Coordinates 4) := B x*(u x)^2
  have hu := (Lp.memLp u).aestronglyMeasurable
  have hF (n : ℕ) : Integrable (F n) := by
    have hT := (continuous_rareFormTruncate n).comp_aestronglyMeasurable hu
    refine (hBu.norm.const_mul (n : ℝ)).mono' ?_ (.of_forall fun x => ?_)
    · refine (hBu.aestronglyMeasurable.mul hT).congr (.of_forall fun x => ?_)
      change (B x*u x)*rareFormTruncate (n : ℝ) (u x) = _
      exact mul_assoc _ _ _
    · change ‖B x*(u x*rareFormTruncate (n : ℝ) (u x))‖ ≤ (n : ℝ)*‖B x*u x‖
      rw [← mul_assoc,norm_mul,Real.norm_eq_abs (rareFormTruncate (n : ℝ) (u x)),
        abs_rareFormTruncate _ _ (by positivity),mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
  have hG : AEStronglyMeasurable G volume := by
    refine (hBu.aestronglyMeasurable.mul hu).congr (.of_forall fun x => ?_)
    change (B x*u x)*u x = B x*(u x)^2
    rw [pow_two,mul_assoc]
  have hFn (n : ℕ) : 0 ≤ᵐ[(volume : Measure (Coordinates 4))] F n :=
    hB.mono fun x hx => by
      dsimp only [F]
      rw [rareFormTruncate_mul_self _ _ (by positivity)]
      exact mul_nonneg hx (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (by positivity)))
  have hMono : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Monotone fun n => ENNReal.ofReal (F n x) :=
    hB.mono fun x hx n m hnm => ENNReal.ofReal_le_ofReal (by
      simp only [F,rareFormTruncate_mul_self _ _ (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_min_left _ (by exact_mod_cast hnm)) (abs_nonneg _)) hx)
  have hEq : (fun x => ‖G x‖ₑ) =ᵐ[(volume : Measure (Coordinates 4))]
      fun x => ⨆ n, ENNReal.ofReal (F n x) := hB.mono fun x hx => by
    change ‖G x‖ₑ = ⨆ n, ENNReal.ofReal (F n x)
    rw [Real.enorm_eq_ofReal (show 0 ≤ G x from mul_nonneg hx (sq_nonneg _))]
    apply le_antisymm
    · obtain ⟨N,hN⟩ := exists_nat_ge |u x|
      refine le_iSup_of_le N ?_
      rw [show F N x = G x by simp only [F,G,rareFormTruncate_of_abs_le hN,pow_two]]
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      change B x*(u x*rareFormTruncate (n : ℝ) (u x)) ≤ B x*(u x)^2
      rw [rareFormTruncate_mul_self _ _ (Nat.cast_nonneg _),← sq_abs (u x),pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)) hx
  refine ⟨hG,?_⟩
  change (∫⁻ x,‖G x‖ₑ) < ⊤
  have hLin : (∫⁻ x,⨆ n, ENNReal.ofReal (F n x)) = ⨆ n, ∫⁻ x,ENNReal.ofReal (F n x) :=
    lintegral_iSup' (f := fun n x => ENNReal.ofReal (F n x))
      (fun n => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hF n).aemeasurable) hMono
  rw [lintegral_congr_ae hEq,hLin]
  refine (iSup_le fun n => ?_).trans_lt (show ENNReal.ofReal C < ⊤ from ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (hFn n)]
  exact ENNReal.ofReal_le_ofReal (hC n)

theorem tendsto_integral_form_mul_truncated_self (u : EuclideanRealL2) (H : Coordinates 4 → ℝ)
    (hHu : AEStronglyMeasurable (fun x => H x*u x) volume)
    (hHsq : Integrable (fun x => |H x| *(u x)^2)) :
    Tendsto (fun n : ℕ => ∫ x,H x*(u x*rareFormTruncate (n : ℝ) (u x)))
      atTop (𝓝 (∫ x,H x*(u x)^2)) := by
  have hu := (Lp.memLp u).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |H x| *(u x)^2)
    (.of_forall fun n => ?_) (.of_forall fun n => .of_forall fun x => ?_) hHsq ?_
  · refine (hHu.mul ((continuous_rareFormTruncate n).comp_aestronglyMeasurable hu)).congr
      (.of_forall fun x => ?_)
    change (H x*u x)*rareFormTruncate (n : ℝ) (u x) = _
    exact mul_assoc _ _ _
  · change ‖H x*(u x*rareFormTruncate (n : ℝ) (u x))‖ ≤ |H x| *(u x)^2
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_rareFormTruncate _ _ (by positivity),← sq_abs (u x),pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)) (abs_nonneg _)
  · refine .of_forall fun x => ?_
    simpa only [Function.comp_def,mul_assoc,pow_two] using
      (tendsto_rareFormTruncate_atTop (u x)).const_mul (H x*u x)

theorem rare_form_energy_of_truncated_inequalities
    (u F : EuclideanRealL2) (h B : Coordinates 4 → ℝ)
    (hh : MemLp h 2 volume) (hu₄ : MemLp (⇑u) 4 volume)
    (hB : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), 0 ≤ B x)
    (hBu : Integrable (fun x => B x*u x)) {μ : ℝ} (hμ : 0 < μ)
    (du : ℕ → Fin 4 → EuclideanRealL2)
    (hGrad : ∀ n : ℕ, hasWeakGradient4 (rareFormTruncateL2 n (Nat.cast_nonneg n) u) (fun i => du n i))
    (hE : ∀ n : ℕ, gradientEnergy4 (fun i => du n i) +
      μ*(∫ x,B x*(u x*rareFormTruncate (n : ℝ) (u x))) ≤
      (∫ x,F x*rareFormTruncate (n : ℝ) (u x))+(∫ x,h x*(u x*rareFormTruncate (n : ℝ) (u x)))) :
    ∃ du₀ : Fin 4 → EuclideanRealL2, hasWeakGradient4 u (fun i => du₀ i) ∧
      Integrable (fun x => B x*(u x)^2) ∧
      gradientEnergy4 (fun i => du₀ i) + μ*(∫ x,B x*(u x)^2) ≤
        (∫ x,F x*u x)+(∫ x,h x*(u x)^2) := by
  have hHsq := hh.norm.integrable_mul (memLp_sq_of_memLp_four hu₄)
  have hH : Integrable (fun x => |h x| *(u x)^2) := by
    simpa only [Real.norm_eq_abs] using hHsq
  have hF (n : ℕ) : (∫ x,F x*rareFormTruncate (n : ℝ) (u x)) ≤ ‖F‖*‖u‖ := by
    refine (integral_mono_ae ((Lp.memLp F).integrable_mul
      (memLp_rareFormTruncate n (Nat.cast_nonneg n) u)) ((Lp.memLp F).integrable_mul (Lp.memLp u)).abs
      (.of_forall fun x => ?_)).trans (integral_abs_rareL2_mul_le F u)
    refine (le_abs_self _).trans ?_
    change |F x*rareFormTruncate (n : ℝ) (u x)| ≤ |F x*u x|
    rw [abs_mul,abs_mul,abs_rareFormTruncate _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  have hT (n : ℕ) : (∫ x,h x*(u x*rareFormTruncate (n : ℝ) (u x))) ≤ ∫ x,|h x| *(u x)^2 := by
    have hBound (x : Coordinates 4) : ‖h x*(u x*rareFormTruncate (n : ℝ) (u x))‖ ≤ |h x| *(u x)^2 := by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_rareFormTruncate _ _ (by positivity),← sq_abs (u x),pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)) (abs_nonneg _)
    have hI := hH.mono' (hh.aestronglyMeasurable.mul ((Lp.memLp u).aestronglyMeasurable.mul
      ((continuous_rareFormTruncate n).comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable)))
      (.of_forall hBound)
    exact integral_mono_ae hI hH (.of_forall fun x =>
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hBound x))
  have hWeighted := integrable_rarePotential_sq_of_truncations u B hB hBu (C := (‖F‖*‖u‖+
      ∫ x,|h x| *(u x)^2)/μ) fun n => (le_div_iff₀ hμ).mpr (by
    have he := (hE n).trans (add_le_add (hF n) (hT n))
    have hg : 0 ≤ gradientEnergy4 (fun i => du n i) :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    nlinarith only [he,hg])
  have hWeightAbs : Integrable (fun x => |B x| *(u x)^2) := hWeighted.congr (hB.mono fun x hx => by
    change B x*(u x)^2 = |B x| *(u x)^2
    rw [abs_of_nonneg hx])
  have hBl := tendsto_integral_form_mul_truncated_self u B hBu.aestronglyMeasurable hWeightAbs
  have hHl := tendsto_integral_form_mul_truncated_self u h
    (hh.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable) hH
  have hUl := tendsto_rareFormTruncateL2_atTop u
  have hFl : Tendsto (fun n : ℕ => ∫ x,F x*rareFormTruncate (n : ℝ) (u x))
      atTop (𝓝 (∫ x,F x*u x)) := by
    simp_rw [mul_comm (F _)]
    refine (tendsto_integral_fixedTest_mul_L2 _ _ hUl F (Lp.memLp F)).congr' (.of_forall fun n => ?_)
    apply integral_congr_ae
    filter_upwards [rareFormTruncateL2_coe n (Nat.cast_nonneg n) u] with x hx
    rw [hx]
  let b (n : ℕ) := (∫ x,F x*rareFormTruncate (n : ℝ) (u x))+
    (∫ x,h x*(u x*rareFormTruncate (n : ℝ) (u x)))-μ*(∫ x,B x*(u x*rareFormTruncate (n : ℝ) (u x)))
  have hE' : ∀ᶠ n in atTop, ∑ i, ‖du n i‖ ^ (2 : ℕ) ≤ b n := .of_forall fun n => by
    have h := hE n
    simp only [gradientEnergy4,rareL2_integral_sq] at h
    dsimp only [b]
    linarith only [h]
  obtain ⟨du₀,hWeak,hFinal⟩ := hasWeakGradient4_of_L2_limit_energy_bound _ _ hUl du hGrad b
    _ ((hFl.add hHl).sub (hBl.const_mul μ)) hE'
  exact ⟨du₀,hWeak,hWeighted,by linarith only [hFinal]⟩

end FixedMass
