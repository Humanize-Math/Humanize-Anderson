import FixedMass.RareMarkedCenteredCellTransport

/-! Uniform bounds for the unit-torus representative of the fixed compact
smooth probe, including its correctly rescaled free image. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

local instance rareMarkedCenteredSmoothProbeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_eventually_rareCentered_marked_unit_probe (d : RareRayleighScales)
    {m : ℝ} (hm : 0 < m) (k : RareWeakPDETest) :
    ∃ M A D : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ 0 ≤ D ∧
      ∀ᶠ n in atTop, ∃ q : UnitTorusDomain,
        unitTorusL2Conjugation (q : UnitTorusL2) = (q : UnitTorusL2) ∧
        @rareCenteredUnitRealification (d.L n) (d.hL₀ n) q = k.asLp ∧
        (∀ᵐ y ∂(volume : Measure UnitTorus), ‖(q : UnitTorusL2) y‖ ≤ (d.L n)^2*A) ∧
        (∀ᵐ y ∂(volume : Measure UnitTorus), ‖bareDomainOperator m q y‖ ≤ (d.L n)^4*D) ∧
        (∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ closedBall (0 : UnitTorus) ((d.L n)⁻¹*M) →
          (q : UnitTorusL2) y = 0 ∧ bareDomainOperator m q y = 0) ∧
        ‖(q : UnitTorusL2)‖ ≤ ‖k.asLp‖ ∧
        ‖bareDomainOperator m q‖ ≤ (d.L n)^2*(‖k.negativeLaplacianAsLp‖+m*‖k.asLp‖) := by
  obtain ⟨A,hA⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  obtain ⟨D₀,hD₀⟩ := k.hasCompactSupport_negativeLaplacian.exists_bound_of_continuous k.continuous_negativeLaplacian
  obtain ⟨M₁,hM₁⟩ := k.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨M₂,hM₂⟩ := k.hasCompactSupport_negativeLaplacian.exists_bound_of_continuousOn continuous_id.continuousOn
  let M := max 0 (max M₁ M₂)
  let D := D₀+m*A
  have hM : 0 ≤ M := le_max_left _ _
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hD₀₀ : 0 ≤ D₀ := (norm_nonneg _).trans (hD₀ 0)
  have hD : 0 ≤ D := add_nonneg hD₀₀ (mul_nonneg hm.le hA₀)
  have hk : ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value := MemLp.coeFn_toLp _
  have hΔ : ⇑k.negativeLaplacianAsLp =ᵐ[(volume : Measure (Coordinates 4))] k.negativeLaplacian := MemLp.coeFn_toLp _
  have hkA : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖k.asLp x‖ ≤ A :=
    hk.mono fun x hx => by
      change k.asLp x = k.value x at hx
      rw [hx]
      exact hA x
  have hΔD : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖k.negativeLaplacianAsLp x‖ ≤ D₀ :=
    hΔ.mono fun x hx => by
      change k.negativeLaplacianAsLp x = k.negativeLaplacian x at hx
      rw [hx]
      exact hD₀ x
  have hk0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall (0 : Coordinates 4) M → k.asLp x = 0 := by
    filter_upwards [hk] with x hx hOut
    change k.asLp x = k.value x at hx
    rw [hx]
    by_contra hn
    exact hOut (by
      rw [mem_closedBall,dist_zero_right]
      exact (hM₁ x (subset_tsupport _ hn)).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hΔ0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall (0 : Coordinates 4) M →
      k.negativeLaplacianAsLp x = 0 := by
    filter_upwards [hΔ] with x hx hOut
    change k.negativeLaplacianAsLp x = k.negativeLaplacian x at hx
    rw [hx]
    by_contra hn
    exact hOut (by
      rw [mem_closedBall,dist_zero_right]
      exact (hM₂ x (subset_tsupport _ hn)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨M,A,D,hM,hA₀,hD,?_⟩
  filter_upwards [eventually_support_subset_rareCenteredOpenCell d.hL k,(tendsto_atTop.1 d.hL) 1]
    with n hn hL₁
  let L := d.L n
  letI : Fact (0 < L) := d.hL₀ n
  have hL : 0 < L := (d.hL₀ n).out
  have hL2 : 0 < L^2 := sq_pos_of_pos hL
  have hMassLe : m/L^2 ≤ m := (div_le_iff₀ hL2).mpr
    (le_mul_of_one_le_right hm.le (one_le_pow₀ hL₁))
  obtain ⟨q,hq,hJq,hJD⟩ := exists_rareCenteredWeakPDETest_unit_domain L m hm k hn
  let F := k.negativeLaplacianAsLp+(m/L^2) • k.asLp
  let v : UnitTorusL2 := (L^2)⁻¹ • bareDomainOperator m q
  have hJV : rareTorusRescaling L v = rareCenteredComplexRestriction L F := by
    change rareTorusRescaling L ((((L^2)⁻¹:ℝ):ℂ) • bareDomainOperator m q) = _
    rw [map_smul]
    exact hJD
  have hE : rareCenteredUnitRealification L q = k.asLp := by
    apply rareCenteredUnitRealification_eq_of_rescaling_restriction L q k.asLp hJq
    filter_upwards [hk] with x hx hOut
    change k.asLp x = k.value x at hx
    rw [hx]
    by_contra h
    exact hOut (rareCenteredOpenCell_subset L (hn (subset_tsupport _ h)))
  have hFD : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖F x‖ ≤ D := by
    filter_upwards [Lp.coeFn_add k.negativeLaplacianAsLp ((m/L^2) • k.asLp),
      Lp.coeFn_smul (m/L^2) k.asLp,hkA,hΔD] with x hx hxs hxk hxΔ
    change ‖(k.negativeLaplacianAsLp+(m/L^2) • k.asLp) x‖ ≤ D
    rw [hx,Pi.add_apply,hxs,Pi.smul_apply]
    refine (norm_add_le _ _).trans (add_le_add hxΔ ?_)
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hm.le hL2.le)]
    exact mul_le_mul hMassLe hxk (norm_nonneg _) hm.le
  have hF0 : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall (0 : Coordinates 4) M → F x = 0 := by
    filter_upwards [Lp.coeFn_add k.negativeLaplacianAsLp ((m/L^2) • k.asLp),
      Lp.coeFn_smul (m/L^2) k.asLp,hk0,hΔ0] with x hx hxs hxk hxΔ hOut
    change (k.negativeLaplacianAsLp+(m/L^2) • k.asLp) x = 0
    rw [hx,Pi.add_apply,hxs,Pi.smul_apply,hxk hOut,hxΔ hOut,smul_zero,add_zero]
  have hVD : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖v x‖ ≤ L^2*D :=
    rareTorusUnscaling_norm_le_of_restriction L v F hJV hFD
  have hDq : bareDomainOperator m q = (L^2) • v := by
    dsimp only [v]
    rw [smul_smul,mul_inv_cancel₀ hL2.ne',one_smul]
  have hDqD : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖bareDomainOperator m q x‖ ≤ L^4*D := by
    rw [hDq]
    filter_upwards [Lp.coeFn_smul (L^2) v,hVD] with x hx hV
    rw [hx,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hL2.le]
    exact (mul_le_mul_of_nonneg_left hV hL2.le).trans_eq (by ring)
  have hPrep (g : EuclideanRealL2) (w : UnitTorusL2)
      (hG : rareTorusRescaling L w = rareCenteredComplexRestriction L g) :
      (rareTorusRescaling L).symm (rareCenteredComplexRestriction L g) = w := by
    rw [← hG,LinearIsometryEquiv.symm_apply_apply]
  have hq0 := rareTorusUnscaling_restriction_support L k.asLp hk0
  have hv0 := rareTorusUnscaling_restriction_support L F hF0
  rw [hPrep k.asLp q hJq] at hq0
  rw [hPrep F v hJV] at hv0
  have hBoth : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ closedBall (0 : UnitTorus) (L⁻¹*M) →
      (q : UnitTorusL2) x = 0 ∧ bareDomainOperator m q x = 0 := by
    rw [hDq]
    filter_upwards [hq0,hv0,Lp.coeFn_smul (L^2) v] with x hxq hxv hx hOut
    refine ⟨hxq hOut,?_⟩
    rw [hx,Pi.smul_apply,hxv hOut,smul_zero]
  have hNorm (g : EuclideanRealL2) (w : UnitTorusL2)
      (hG : rareTorusRescaling L w = rareCenteredComplexRestriction L g) : ‖w‖ ≤ ‖g‖ := by
    rw [← (rareTorusRescaling L).norm_map w,hG,← rareCenteredComplexRestrictionCLM_apply]
    exact ((rareCenteredComplexRestrictionCLM L).le_opNorm g).trans
      ((mul_le_mul_of_nonneg_right (rareCenteredComplexRestrictionCLM_norm_le L) (norm_nonneg _)).trans_eq (one_mul _))
  have hDN : ‖bareDomainOperator m q‖ ≤ L^2*(‖k.negativeLaplacianAsLp‖+m*‖k.asLp‖) := by
    rw [hDq,norm_smul,Real.norm_of_nonneg hL2.le]
    apply mul_le_mul_of_nonneg_left _ hL2.le
    refine (hNorm F v hJV).trans ((norm_add_le _ _).trans (add_le_add_left ?_ _))
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hm.le hL2.le)]
    exact mul_le_mul_of_nonneg_right hMassLe (norm_nonneg _)
  exact ⟨q,hq,hE,rareTorusUnscaling_norm_le_of_restriction L q k.asLp hJq hkA,hDqD,hBoth,
    hNorm k.asLp q hJq,hDN⟩

end
end RareRayleighScales
end FixedMass
