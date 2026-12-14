import FixedMass.RareMarkedCenteredCommLimit

/-! Cutoff commutation for every continuous compact cutoff used in the
marked addition passage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem norm_rareEuclideanCutoffMultiplication_sub_le {χ ψ : Coordinates 4 → ℝ}
    (hχ : Measurable χ) (hψ : Measurable ψ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, ψ x ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hClose : ∀ x, ‖χ x-ψ x‖ ≤ ε) :
    ‖rareEuclideanCutoffMultiplication χ hχ hχ₀ hχ₁-rareEuclideanCutoffMultiplication ψ hψ hψ₀ hψ₁‖ ≤ ε := by
  let M := rareEuclideanCutoffMultiplication χ hχ hχ₀ hχ₁
  let N := rareEuclideanCutoffMultiplication ψ hψ hψ₀ hψ₁
  change ‖M-N‖ ≤ ε
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (M u) (N u),rareEuclideanCutoffMultiplication_coe χ hχ hχ₀ hχ₁ u,
    rareEuclideanCutoffMultiplication_coe ψ hψ hψ₀ hψ₁ u] with x hM hχu hψu
  change ‖(M u-N u) x‖ ≤ _
  rw [hM,Pi.sub_apply,hχu,hψu,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hClose x) (norm_nonneg _)

theorem RareRayleighScales.tendsto_rareCentered_marked_cutoff_commutator (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re)
    {χ : Coordinates 4 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (h₀ : ∀ x, 0 ≤ χ x) (h₁ : ∀ x, χ x ≤ 1) (u : EuclideanRealL2) :
    let M := rareEuclideanCutoffMultiplication χ hχ.measurable h₀ h₁
    let A (j n : ℕ) := d.markedResponse hm hα.le (fun j n => (U j n).operator (sample j n)) j n
    let W (p : ℕ × ℕ) :=
      @rareCenteredRealize (d.L p.2) (d.hL₀ p.2) (@rareTransportOperator (d.L p.2) (d.hL₀ p.2) (A p.1 p.2))
    Tendsto (fun p => M (W p u)-W p (M u)) rareIteratedLimit (𝓝 0) := by
  intro M A W
  let C := (m+1+α⁻¹)/δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hAw : ∀ᶠ p in rareIteratedLimit, ‖A p.1 p.2‖ ≤ C :=
    d.markedResponse_eventually_norm_le hm hα hδ (fun j n => (U j n).operator (sample j n))
      (fun j n => (U j n).operator_inner_symmetric (sample j n)) hGap
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C := hAw.mono fun p hp => by
    letI : Fact (0 < d.L p.2) := d.hL₀ p.2
    refine (rareCenteredRealize_norm_le _).trans ?_
    rw [rareTransportOperator_norm]
    exact hp
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := (ε/2)/(2*C*‖u‖+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ψ,hψ,hψc,hψ₀,hψ₁,hClose⟩ := exists_rareSmooth_unitInterval_uniform_approximation hχ hχc h₀ h₁ hη
  let N := rareEuclideanCutoffMultiplication ψ hψ.continuous.measurable hψ₀ hψ₁
  have hDiff : ‖M-N‖ ≤ η := norm_rareEuclideanCutoffMultiplication_sub_le hχ.measurable
    hψ.continuous.measurable h₀ h₁ hψ₀ hψ₁ hη.le (fun x => by rw [norm_sub_rev]; exact hClose x)
  have hSmooth : Tendsto (fun p => ‖N (W p u)-W p (N u)‖) rareIteratedLimit (𝓝 0) :=
    d.tendsto_rareCentered_marked_commutator_smooth hm hδ hα U sample hGap hψ hψc hψ₀ hψ₁ u
  filter_upwards [hW,Metric.tendsto_nhds.1 hSmooth (ε/2) (half_pos hε)] with p hp hS
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)] at hS
  rw [dist_zero_right]
  have hErr : ‖(M-N) (W p u)-W p ((M-N) u)‖ ≤ 2*C*‖u‖*η := by
    have hWu : ‖W p u‖ ≤ C*‖u‖ := ((W p).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have hMu : ‖(M-N) u‖ ≤ η*‖u‖ := ((M-N).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _))
    have h₁' : ‖(M-N) (W p u)‖ ≤ η*(C*‖u‖) :=
      ((M-N).le_opNorm _).trans (mul_le_mul hDiff hWu (norm_nonneg _) hη.le)
    have h₂' : ‖W p ((M-N) u)‖ ≤ C*(η*‖u‖) :=
      ((W p).le_opNorm _).trans (mul_le_mul hp hMu (norm_nonneg _) hC)
    exact ((norm_sub_le _ _).trans (add_le_add h₁' h₂')).trans_eq (by ring)
  have hSmall : 2*C*‖u‖*η ≤ ε/2 := by
    dsimp only [η]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hε.le]
  rw [show M (W p u)-W p (M u) = (N (W p u)-W p (N u))+
      ((M-N) (W p u)-W p ((M-N) u)) by
    simp only [ContinuousLinearMap.sub_apply,map_sub]
    abel]
  have hTri := norm_add_le (N (W p u)-W p (N u)) ((M-N) (W p u)-W p ((M-N) u))
  linarith only [hS,hErr,hSmall,hTri]

end FixedMass
