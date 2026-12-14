import FixedMass.RareOrdinaryLocalMultiplier
import FixedMass.RareRayleighFiniteTestedEquation
import FixedMass.RareRayleighTestedLinear

/-! Locally uniform multiplier convergence at bounded zoom gives the
tested ordinary limiting resolvent equation on the selected sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem tested_weak_equation_of_local_multiplier (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (b : ℕ)
    (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (h : EuclideanRealL2)
    (hGap : ∀ n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ b n)) δ ((U b n).operator (ω n)))
    (hR : ∀ g f, Tendsto (fun n ↦ ⟪g,d.centeredInverse hm (fun j n ↦ (U j n).operator (ω n)) b n f⟫_ℝ)
      atTop (𝓝 ⟪g,R f⟫_ℝ))
    (hLocal : ∀ M (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ Metric.closedBall (0 : Coordinates 4) M →
        |(d.baseline n)*(U b n).value (ω n,torusProjection4 1 ((d.L n)⁻¹ • x))-h x| < e) :
    ∀ f k : RareWeakPDETest,
      ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ+⟪k.asLp,d.correction b (R f.asLp)⟫_ℝ -
        (∫ x,h x*(k.value x*R f.asLp x)) = ⟪k.asLp,f.asLp⟫_ℝ := by
  intro f k
  let A (j n : ℕ) := (U j n).operator (ω n)
  let y (n : ℕ) := d.centeredInverse hm A b n f.asLp
  let V (n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
    (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A b n))
  let C (n : ℕ) := d.centeredCorrection hm b n (y n)
  let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
    (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
  have hy (g : EuclideanRealL2) : Tendsto (fun n ↦ ⟪g,y n⟫_ℝ) atTop (𝓝 ⟪g,R f.asLp⟫_ℝ) := hR g f.asLp
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto (d.s b) (d.hs b)).subset_closedBall (0 : ℝ)
  have hBs (n : ℕ) : d.s b n ≤ B := by
    have hh := hB (mem_range_self n)
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos b n).le] using hh
  have hB₀ : 0 ≤ B := (d.s_pos b 0).le.trans (hBs 0)
  have hNorm (n : ℕ) : ‖y n‖ ≤ (B/δ)*‖f.asLp‖ := by
    have hG (v : UnitTorusDomain) : (δ/d.τ b n)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m (d.τ b n) hm (d.hτ₀ b n) (A b n) v⟫_ℂ).re := by
      simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ b n).le] using hGap n v
    have hh := d.centeredInverse_norm_le hm hδ A b n ((U b n).operator_inner_symmetric (ω n)) hG
    exact ((d.centeredInverse hm A b n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hh.trans (div_le_div_of_nonneg_right (hBs n) hδ.le)) (norm_nonneg _))
  have hSupp (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ centeredFundamentalCell4 (d.L n) → y n x = 0 := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    let E := centeredTorusL2Embedding (d.L n)
    let w := rareRealOperator (d.periodInverse hm A b n) (E.toContinuousLinearMap.adjoint f.asLp)
    have hY : y n = E w := rfl
    filter_upwards [centeredTorusL2Embedding_coe (d.L n) w] with x hx hOut
    rw [hY,hx,indicator_of_not_mem hOut]
  have hV := tendsto_rareOrdinary_local_multiplier_test d.L d.hL₀ (U b) ω y (R f.asLp) h k
    (show 0 ≤ (B/δ)*‖f.asLp‖ by positivity) hNorm hy hSupp
    (by simpa only [baseline] using hLocal)
  have hMass := (d.mass_lim m).mul (hy k.asLp)
  rw [zero_mul] at hMass
  have hCorr : Tendsto C atTop (𝓝 (d.correction b (R f.asLp))) :=
    (d.centeredInverse_tested_linear_limits hm hδ U ω b hGap R f k hR).1
  have hS : Tendsto fL atTop (𝓝 f.asLp) :=
    tendsto_centeredTorusL2Embedding_restriction d.L d.hL₀ d.hL f.asLp
  have hFin := d.eventually_centered_exact_ordinary_unsmoothed_equation hm hδ U ω b hGap f k
  have hL := (((hy k.negativeLaplacianAsLp).add hMass).add
      ((tendsto_const_nhds (x := k.asLp)).inner hCorr)).sub hV
  rw [add_zero] at hL
  exact tendsto_nhds_unique hL (((tendsto_const_nhds (x := k.asLp)).inner hS).congr'
    (hFin.mono fun _ hn ↦ by simpa only [baseline,Complex.ofReal_inv] using hn.symm))

end RareRayleighScales
end FixedMass
