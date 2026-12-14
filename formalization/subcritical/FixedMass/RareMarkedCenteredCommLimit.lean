import FixedMass.RareMarkedEmbeddingCommutator
import FixedMass.RareMarkedDenseLimit
import FixedMass.RareMarkedChartLimit
import FixedMass.RareMarkedPhysicalReplacement

/-! Strong cutoff commutation of the centered physical marked response
on all fixed real (L^2) inputs. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

theorem tendsto_rareCentered_marked_commutator_smooth (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    {χ : Coordinates 4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1) (u : EuclideanRealL2) :
    let M := rareEuclideanCutoffMultiplication χ hχ.continuous.measurable h₀ h₁
    let A (j n : ℕ) := d.markedResponse hm hα.le (fun j n => (U j n).operator (sample j n)) j n
    let W (p : ℕ × ℕ) :=
      @rareCenteredRealize (d.L p.2) (d.hL₀ p.2) (@rareTransportOperator (d.L p.2) (d.hL₀ p.2) (A p.1 p.2))
    Tendsto (fun p => ‖M (W p u)-W p (M u)‖) rareIteratedLimit (𝓝 0) := by
  intro M A W
  let T (p : ℕ × ℕ) := (U p.1 p.2).operator (sample p.1 p.2)
  let A' (j n : ℕ) := M*W (j,n)-W (j,n)*M
  have hM : ‖M‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [rareEuclideanCutoffMultiplication_coe χ hχ.continuous.measurable h₀ h₁ v] with x hx
    change ‖M v x‖ ≤ _
    rw [hx,norm_mul,Real.norm_of_nonneg (h₀ x)]
    exact mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _)
  let C := (m+1+α⁻¹)/δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAw : ∀ᶠ p in rareIteratedLimit, ‖A p.1 p.2‖ ≤ C :=
    d.markedResponse_eventually_norm_le hm hα hδ (fun j n => T (j,n))
      (fun j n => (U j n).operator_inner_symmetric (sample j n)) hGap
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C := hAw.mono fun p hp => by
    letI : Fact (0 < d.L p.2) := d.hL₀ p.2
    refine (rareCenteredRealize_norm_le _).trans ?_
    rw [rareTransportOperator_norm]
    exact hp
  have hC' : ∀ᶠ p in rareIteratedLimit, ‖A' p.1 p.2‖ ≤ 2*C := hW.mono fun p hp => by
    change ‖M*W p-W p*M‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _) |>.trans ?_)
    calc
      _ ≤ 1*C+C*1 := add_le_add (mul_le_mul hM hp (norm_nonneg _) zero_le_one)
        (mul_le_mul hp hM (norm_nonneg _) hC)
      _ = _ := by ring
  let P (v : EuclideanRealL2) : Prop :=
    ∃ (f : Coordinates 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f),
      v = (hf.continuous.memLp_of_hasCompactSupport hFc).toLp f
  have hApprox (v : EuclideanRealL2) {ε : ℝ} (hε : 0 < ε) : ∃ w, P w ∧ ‖v-w‖ < ε := by
    obtain ⟨f,hf,hFc,h⟩ := exists_rareSmooth_compact_approximation_l2 v hε
    exact ⟨_,⟨f,hf,hFc,rfl⟩,h⟩
  have hGapSquare (j n : ℕ) : physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ (T (j,n)) := by
    let r := Real.sqrt (d.τ j n)
    have hr : 0 < r := Real.sqrt_pos.mpr (d.hτ₀ j n)
    let G (t : {x : ℝ // 0 < x}) : Prop :=
      ∀ v : UnitTorusDomain, (δ/t.1)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m t.1 hm t.2 (T (j,n)) v⟫_ℂ).re
    have hTime : (⟨r^2,pow_pos hr 2⟩ : {x : ℝ // 0 < x}) = ⟨d.τ j n,d.hτ₀ j n⟩ :=
      Subtype.ext (Real.sq_sqrt (d.hτ₀ j n).le)
    change G ⟨r^2,pow_pos hr 2⟩
    rw [hTime]
    exact hGap j n
  have hReality (j n : ℕ) (v : UnitTorusL2) :
      unitTorusL2Conjugation (A j n v) = A j n (unitTorusL2Conjugation v) := by
    have hInv := screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ j n) (div_pos hδ (d.hτ₀ j n))
      (T (j,n)) ((U j n).operator_inner_symmetric (sample j n)) (hGap j n)
    exact physical_marked_conjugation_commutes hm hα (d.hτ₀ j n) (U j n) (sample j n) hInv v
  have hSmooth (v : EuclideanRealL2) (hv : P v) :
      Tendsto (fun p : ℕ × ℕ => ‖A' p.1 p.2 v‖) rareIteratedLimit (𝓝 0) := by
    obtain ⟨f,hf,hFc,rfl⟩ := hv
    let χC (x : Coordinates 4) := (χ x : ℂ)
    let fC (x : Coordinates 4) := (f x : ℂ)
    have hχC : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ
    have hfC : ContDiff ℝ ∞ fC := Complex.ofRealCLM.contDiff.comp hf
    have hχCc : HasCompactSupport χC := hχc.comp_left Complex.ofReal_zero
    have hfCc : HasCompactSupport fC := hFc.comp_left Complex.ofReal_zero
    have hχReal (x : Coordinates 4) : conj (χC x) = χC x := Complex.conj_ofReal _
    let g : EuclideanRealL2 := (hf.continuous.memLp_of_hasCompactSupport hFc).toLp f
    have h := d.tendsto_physical_marked_chart_commutator hm hδ hα U sample hGapSquare hχC hχCc hχReal hfC hfCc
    let Y (n : ℕ) := @torusMultiplication (d.L n) (d.hL₀ n) (d.chartSmoothCutoff n hχC hχCc)
    let k (n : ℕ) := d.chartSmoothTest n hfC hfCc
    let Wₗ (j n : ℕ) := @rareTransportOperator (d.L n) (d.hL₀ n) (A j n)
    change Tendsto (fun p : ℕ × ℕ => ‖Y p.2 (Wₗ p.1 p.2 (k p.2))-Wₗ p.1 p.2 (Y p.2 (k p.2))‖)
      rareIteratedLimit (𝓝 0) at h
    refine h.congr' ?_
    apply Filter.eventually_curry_iff.2
    refine .of_forall fun j => ?_
    filter_upwards [d.eventually_support_chartSmooth hχc,d.eventually_support_chartSmooth hfCc] with n hn hfSn
    letI : Fact (0 < d.L n) := d.hL₀ n
    have hχSn : tsupport χC ⊆ rareCenteredOpenCell (d.L n) := (closure_mono fun x hx => by
      change (χ x : ℂ) ≠ 0 at hx
      exact fun he => hx (by simp [he])).trans hn
    have hvEq : d.restriction n g = k n := by
      change rareCenteredComplexRestriction (d.L n) g = d.chartSmoothTest n hfC hfCc
      rw [chartSmoothTest,dif_pos hfSn]
      exact rareCenteredComplexRestriction_smooth (d.L n) hf hFc hfSn
    have hMEq : Y n = torusMultiplication (rareCenteredRealCutoff (d.L n) hχ.continuous hχc hn) := by
      change torusMultiplication (d.chartSmoothCutoff n hχC hχCc) = _
      rw [chartSmoothCutoff,dif_pos hχSn,rareCenteredRealCutoff,rareCenteredContinuousPeriodization_smooth]
    have hComm := rareCenteredRealize_cutoff_commutator_norm (d.L n) (A j n) (hReality j n)
      hχ.continuous hχc hn h₀ h₁ g
    change ‖Y n (Wₗ j n (k n))-Wₗ j n (Y n (k n))‖ = ‖M (W (j,n) g)-W (j,n) (M g)‖
    rw [hMEq,← hvEq]
    exact hComm.symm
  exact tendsto_rareNorm_of_dense_probes (H := fun _ => EuclideanRealL2) A'
    (mul_nonneg (by norm_num) hC) hC' P hApprox hSmooth u

end RareRayleighScales
end FixedMass
