import FixedMass.RareRayleighInverseSubsequence
import FixedMass.RareRayleighInverseTight
import FixedMass.RareWeakLinearPassage

/-! The three linear terms in the tested rare weak equation converge
for the actual screened resolvent along the common sample sequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem centeredInverse_tested_linear_limits_scaled_smoothing (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (b : ℕ)
    (hGap : ∀ n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ b n)) δ ((U b n).operator (ω n)))
    (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (f k : RareWeakPDETest)
    (hR : ∀ q y, Tendsto (fun n => ⟪q,d.centeredInverse hm (fun i n => (U i n).operator (ω n)) b n y⟫_ℝ)
      atTop (𝓝 ⟪q,R y⟫_ℝ)) :
    let u (n : ℕ) := d.centeredInverse hm (fun i n => (U i n).operator (ω n)) b n f.asLp
    let S (j n : ℕ) := @rareCenteredSmoothing (d.L n) (d.hL₀ n) (α*d.s j n) (mul_nonneg hα.le (d.s_pos j n).le)
    let c (n : ℕ) := d.centeredCorrection hm b n (u n)
    let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
    Tendsto c atTop (𝓝 (d.correction b (R f.asLp))) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.asLp,c p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.asLp,d.correction b (R f.asLp)⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.asLp,fL p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.asLp,f.asLp⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.negativeLaplacianAsLp,u p.2⟫_ℝ +
        d.mass m p.2*⟪S p.1 p.2 k.asLp,u p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ) := by
  intro u S c fL
  let A (i n : ℕ) := (U i n).operator (ω n)
  have hGap' (n : ℕ) (v : UnitTorusDomain) : (δ/d.τ b n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ b n) hm (d.hτ₀ b n) (A b n) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ b n).le] using hGap n v
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (d.s b) (d.hs b)).subset_closedBall (0 : ℝ)
  have hKn (n : ℕ) : d.s b n ≤ K := by
    have h := hK (mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos b n).le] at h
    exact h
  have hK₀ : 0 ≤ K := (d.s_pos b 0).le.trans (hKn 0)
  let B := (K/δ)*‖f.asLp‖
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hK₀ hδ.le) (norm_nonneg _)
  have hNorm (n : ℕ) : ‖u n‖ ≤ B := by
    have hA := d.centeredInverse_norm_le hm hδ A b n ((U b n).operator_inner_symmetric (ω n)) (hGap' n)
    exact ((d.centeredInverse hm A b n).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hA.trans (div_le_div_of_nonneg_right (hKn n) hδ.le)) (norm_nonneg _))
  have hWeak (q : EuclideanRealL2) : Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,R f.asLp⟫_ℝ) := hR q f.asLp
  obtain ⟨M₀,hM₀⟩ := f.compact.isBounded.subset_closedBall (0 : Coordinates 4)
  have hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ Metric.closedBall 0 (max 0 M₀) → f.asLp x = 0 := by
    have hAE : ⇑f.asLp =ᵐ[(volume : Measure (Coordinates 4))] f.value := MemLp.coeFn_toLp _
    filter_upwards [hAE] with x hx hOut
    rw [hx]
    by_contra hf
    exact hOut (Metric.closedBall_subset_closedBall (le_max_right _ _) (hM₀ (subset_tsupport _ hf)))
  have hTight := d.centeredInverse_tight_of_supported_source hm hδ U ω b (.of_forall hGap) f.asLp (le_max_left _ _) hf
  let t (j n : ℕ) := α*d.s j n
  let t₀ (j : ℕ) := α*(d.η j)^2
  have ht (j n : ℕ) : 0 < t j n := mul_pos hα (d.s_pos j n)
  have ht₀ (j : ℕ) : 0 < t₀ j := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
  have htLim (j : ℕ) : Tendsto (t j) atTop (𝓝 (t₀ j)) := (d.hs j).const_mul α
  have hη : Tendsto t₀ atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (d.hη.pow 2).const_mul α
  obtain ⟨C,_,hC,hCorr,hSource,hLap⟩ := exists_rareWeakLinearPassage d.L (d.mass m) (d.s b) d.hL₀
    (d.mass_pos hm) (d.s_pos b) (sq_pos_of_pos (d.hη₀ b)) d.hL (d.mass_lim m) (d.hs b)
    t ht t₀ ht₀ htLim hη
    u f.asLp (R f.asLp) hB hNorm hWeak hTight k
  have hCan : Tendsto c atTop (𝓝 (d.correction b (R f.asLp))) :=
    tendsto_rareCenteredCorrection_of_tight_weak d.L (d.mass m) (d.s b) d.hL₀ (d.mass_pos hm)
      (d.s_pos b) (sq_pos_of_pos (d.hη₀ b)) d.hL (d.mass_lim m) (d.hs b) u (R f.asLp) hB hNorm hWeak hTight
  have hId : C (R f.asLp) = d.correction b (R f.asLp) := tendsto_nhds_unique hC hCan
  rw [hId] at hCorr
  exact ⟨hCan,hCorr,hSource,hLap⟩
theorem centeredInverse_tested_linear_limits (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (b : ℕ)
    (hGap : ∀ n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ b n)) δ ((U b n).operator (ω n)))
    (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (f k : RareWeakPDETest)
    (hR : ∀ q y, Tendsto (fun n => ⟪q,d.centeredInverse hm (fun i n => (U i n).operator (ω n)) b n y⟫_ℝ)
      atTop (𝓝 ⟪q,R y⟫_ℝ)) :
    let u (n : ℕ) := d.centeredInverse hm (fun i n => (U i n).operator (ω n)) b n f.asLp
    let S (j n : ℕ) := @rareCenteredSmoothing (d.L n) (d.hL₀ n) (d.s j n) (d.s_pos j n).le
    let c (n : ℕ) := d.centeredCorrection hm b n (u n)
    let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
    Tendsto c atTop (𝓝 (d.correction b (R f.asLp))) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.asLp,c p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.asLp,d.correction b (R f.asLp)⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.asLp,fL p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.asLp,f.asLp⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.negativeLaplacianAsLp,u p.2⟫_ℝ +
        d.mass m p.2*⟪S p.1 p.2 k.asLp,u p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ) := by
  simpa only [one_mul] using
    d.centeredInverse_tested_linear_limits_scaled_smoothing hm hδ zero_lt_one U ω b hGap R f k hR

end RareRayleighScales
end FixedMass
