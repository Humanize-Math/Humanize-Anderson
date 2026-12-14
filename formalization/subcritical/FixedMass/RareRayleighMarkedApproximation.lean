import FixedMass.RareMarkedCenteredReplacement
import FixedMass.RareRescaledDomainSolution
import FixedMass.RareRayleighInverseTight
import FixedMass.RareCenteredLowFrequency
import FixedMass.RareCenteredGraphPairing
import FixedMass.RareMarkedActualAddition

/-! The screened solution is strongly approximated by the actual marked
response in the iterated limit of the rare weak equation. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareRayleighMarkedApproximationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem centeredRestriction_realification_of_real (L : ℝ) [Fact (0 < L)]
    (p : UnitTorusL2) (hp : unitTorusL2Conjugation p = p) :
    rareCenteredComplexRestriction L (rareCenteredUnitRealification L p) = rareTorusRescaling L p := by
  let E := centeredTorusL2Embedding L
  let R := E.toContinuousLinearMap.adjoint
  let q := rareTorusRescaling L p
  let v := (Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))) q
  have hRE : R (E v) = v := by
    have h := E.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp E.norm_map
    exact congrArg (fun A : TorusRealL2 L →L[ℝ] TorusRealL2 L => A v) h
  have hQ := rareTorusRescaling_conjugation_coe L p
  rw [hp] at hQ
  change rareTorusComplexify L (rareCenteredTorusRestriction L (E v)) = q
  rw [rareCenteredTorusRestriction_eq_adjoint,show E.toContinuousLinearMap.adjoint (E v) = v from hRE]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL v,
    Complex.reCLM.coeFn_compLpL (p := 2) q,hQ] with x hx hV hReal
  change rareTorusComplexify L v x = (v x : ℂ) at hx
  change v x = (q x).re at hV
  change q x = conj (q x) at hReal
  rw [hx,hV]
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im hReal
    simp only [Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith only [h]

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem tendsto_centeredInverse_marked_approximation_of_added_morrey (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α a D : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (ha : 0 < a) (_hD : 0 ≤ D)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (b : ℕ)
    (f : RareWeakPDETest) (u : EuclideanRealL2) :
    let A (j n : ℕ) := (U j n).operator (ω n)
    let y (n : ℕ) := d.centeredInverse hm A b n f.asLp
    let Q (j n : ℕ) := A j n-A b n
    let B (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (Q j n))
    (∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ (A j n)) →
    (∀ v : EuclideanRealL2, Tendsto (fun n => ⟪v,y n⟫_ℝ) atTop (𝓝 ⟪v,u⟫_ℝ)) →
    (∀ j, ∀ᶠ n in atTop, ‖B j n (y n)‖ ≤ D*(d.η j)^(a-2)) →
    Tendsto (fun p : ℕ × ℕ => ‖y p.2-d.centeredMarkedResponse hm hα A p u‖)
      rareIteratedLimit (𝓝 0) := by
  intro A y Q B hGap hWeak hAdded
  have hGap' (j n : ℕ) (v : UnitTorusDomain) : (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (A j n) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n v
  have hGraph (n : ℕ) := @exists_rare_rescaled_screened_domain_solution (d.L n) (d.hL₀ n) m
    (d.τ b n) δ hm (d.hτ₀ b n) hδ (A b n) ((U b n).operator_inner_symmetric (ω n))
    ((U b n).operator_conjugation_commutes (ω n)) (hGap' b n) f.asLp
  choose p g hpReal hpId hpNorm hgNorm hEq hBare hForce using hGraph
  have he (n : ℕ) : @rareCenteredUnitRealification (d.L n) (d.hL₀ n) (p n) = y n := hpId n
  have hChart (n : ℕ) : @rareTorusRescaling (d.L n) (d.hL₀ n) (p n) = d.restriction n (y n) := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    change rareTorusRescaling (d.L n) (p n) = rareCenteredComplexRestriction (d.L n) (y n)
    rw [← he n,centeredRestriction_realification_of_real (d.L n) _ (hpReal n)]
  have hSupp (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0 := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    rw [← he n]
    filter_upwards [rareCenteredUnitRealification_coe (d.L n) (p n)] with x hx hOut
    rw [hx,indicator_of_not_mem hOut]
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (d.s b) (d.hs b)).subset_closedBall (0 : ℝ)
  have hKn (n : ℕ) : d.s b n ≤ K := by
    have hh := hK (mem_range_self n)
    rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos b n).le] at hh
  let M := (K/δ)*‖f.asLp‖
  have hM : 0 ≤ M := mul_nonneg (div_nonneg ((d.s_pos b 0).le.trans (hKn 0)) hδ.le) (norm_nonneg _)
  have hy (n : ℕ) : ‖y n‖ ≤ M := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    rw [← he n]
    exact (rareCenteredUnitRealification_norm_le (d.L n) (p n)).trans ((hpNorm n).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hKn n) hδ.le) (norm_nonneg _)))
  obtain ⟨M₀,hM₀⟩ := f.compact.isBounded.subset_closedBall (0 : Coordinates 4)
  have hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall 0 (max 0 M₀) → f.asLp x = 0 := by
    have hAE : ⇑f.asLp =ᵐ[(volume : Measure (Coordinates 4))] f.value := MemLp.coeFn_toLp _
    filter_upwards [hAE] with x hx hOut
    rw [hx]
    by_contra hn
    exact hOut (closedBall_subset_closedBall (le_max_right _ _) (hM₀ (subset_tsupport _ hn)))
  have hTight := d.centeredInverse_tight_of_supported_source hm hδ U ω b (.of_forall (hGap b)) f.asLp
    (le_max_left _ _) hf
  let C := (1+δ⁻¹)*‖f.asLp‖
  let F (j n : ℕ) := g n - freeCorrection m (d.τ b n) hm (d.hτ₀ b n) (p n) - Q j n (p n)
  have hScale (j n : ℕ) : ‖B j n (y n)‖ = d.baseline n*‖Q j n (p n)‖ := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    have hReal : unitTorusL2Conjugation (Q j n (p n)) = Q j n (p n) := by
      dsimp only [Q,A]
      simp only [ContinuousLinearMap.sub_apply,map_sub,ScreeningPotentialSection.operator_conjugation_commutes,hpReal n]
    change ‖rareCenteredRealize ((d.baseline n : ℂ) • rareTransportOperator (d.L n) (Q j n))
      (y n)‖ = d.baseline n*‖Q j n (p n)‖
    rw [← he n,rareCenteredScale_apply (d.L n) (Q j n) (p n) (hpReal n) (d.baseline n),norm_smul,
      Real.norm_of_nonneg (d.baseline_pos n).le,rareCenteredUnitRealification_norm_eq (d.L n) _ hReal]
  have hF (j : ℕ) : ∀ᶠ n in atTop, ‖F j n‖ ≤ (d.L n)^2*(C+D*(d.η j)^(a-2)) := by
    filter_upwards [hAdded j] with n hn
    rw [hScale j n] at hn
    have hn' := mul_le_mul_of_nonneg_left hn (sq_nonneg (d.L n))
    rw [← mul_assoc,d.scale_baseline,one_mul] at hn'
    exact ((norm_sub_le _ _).trans (add_le_add (hForce n) hn')).trans_eq (by ring)
  have hErr : Tendsto (fun p : ℕ × ℕ => d.τ p.1 p.2*‖F p.1 p.2‖) rareIteratedLimit (𝓝 0) := by
    let J (j n : ℕ) := d.s j n*(C+D*(d.η j)^(a-2))
    have hS (j : ℕ) : (d.η j)^2*(d.η j)^(a-2) = (d.η j)^a := by
      rw [← Real.rpow_two,← Real.rpow_add (d.hη₀ j)]
      congr 1
      ring
    have hA := ((d.hη.rpow_const (p := a) (Or.inr ha.le)).const_mul D)
    rw [Real.zero_rpow ha.ne',mul_zero] at hA
    have hC := (d.hη.pow 2).mul_const C
    norm_num only [zero_pow, Nat.reduceEqDiff, ne_eq, not_false_eq_true, zero_mul] at hC
    have hOuter : Tendsto (fun j => (d.η j)^2*(C+D*(d.η j)^(a-2))) atTop (𝓝 0) := by
      have h := hC.add hA
      rw [add_zero] at h
      refine h.congr fun j => ?_
      change (d.η j)^2*C+D*(d.η j)^a = _
      rw [mul_add,mul_left_comm ((d.η j)^2) D,hS]
    have hLim : Tendsto (fun p : ℕ × ℕ => J p.1 p.2) rareIteratedLimit (𝓝 0) :=
      tendsto_rareIteratedLimit_of_fixed_limits (fun j => (d.hs j).mul_const _) hOuter
    refine squeeze_zero' (.of_forall fun p => mul_nonneg (d.hτ₀ p.1 p.2).le (norm_nonneg _)) ?_ hLim
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun j => (hF j).mono fun n hn => ?_
    exact (mul_le_mul_of_nonneg_left hn (d.hτ₀ j n).le).trans_eq (by dsimp only [J,s]; ring)
  have hEquation : ∀ᶠ w : ℕ × ℕ in rareIteratedLimit,
      screenedOperator m (d.τ b w.2) hm (d.hτ₀ b w.2) (A w.1 w.2-Q w.1 w.2) (p w.2) = g w.2 := by
    refine .of_forall fun w => ?_
    rw [show A w.1 w.2-Q w.1 w.2 = A b w.2 by dsimp only [Q]; abel]
    exact hEq w.2
  have hPeriodic := d.tendsto_rareMarkedPhysical_replacement hm hα hα' hδ (d.τ b) (d.hτ₀ b) A Q
    (fun j n => (U j n).operator_inner_symmetric (ω n)) hGap' p g hEquation y u hM hy hWeak hTight hChart hErr
  have hReal : ∀ᶠ w : ℕ × ℕ in rareIteratedLimit, ∀ v,
      unitTorusL2Conjugation (d.markedResponse hm hα.le A w.1 w.2 v) =
        d.markedResponse hm hα.le A w.1 w.2 (unitTorusL2Conjugation v) := by
    refine .of_forall fun w v => ?_
    have hInv := screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ w.1 w.2) (div_pos hδ (d.hτ₀ w.1 w.2))
      (A w.1 w.2) ((U w.1 w.2).operator_inner_symmetric (ω w.2)) (hGap' w.1 w.2)
    exact physical_marked_conjugation_commutes hm hα (d.hτ₀ w.1 w.2) (U w.1 w.2) (ω w.2) hInv v
  exact d.tendsto_rareCentered_marked_replacement (d.markedResponse hm hα.le A) hReal y u
    (.of_forall hSupp) hPeriodic

end RareRayleighScales
end FixedMass
