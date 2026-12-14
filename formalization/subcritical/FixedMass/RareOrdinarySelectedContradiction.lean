import FixedMass.RareOrdinaryPositiveThreshold
import FixedMass.RareOrdinaryMultiscaleSelection

/-! The limiting ordinary equation consumes the same varying sequence
of actual observations selected by the rare-event argument. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem eta_zero_eq_one_of_final_time (d : RareRayleighScales)
    (ht : ∀ n, d.τ 0 n = ((d.L n)⁻¹)^2) : d.η 0 = 1 := by
  have h : Tendsto (fun n ↦ (d.L n)^2*d.τ 0 n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [ht,← mul_pow,mul_inv_cancel₀ (d.hL₀ n).out.ne',one_pow]
  have h' := tendsto_nhds_unique (d.hs 0) h
  simpa only [Real.sqrt_sq (d.hη₀ 0).le,Real.sqrt_one] using congrArg Real.sqrt h'

private theorem centeredInverse_at_final_time (d : RareRayleighScales)
    {m : ℝ} (hm : 0 < m) (A : ℕ → ℕ → UnitTorusOperator)
    (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (h : d.τ 0 n = τ) :
    d.centeredInverse hm A 0 n =
      @rareCenteredRealize (d.L n) (d.hL₀ n)
        (@rareScaledScreenedInverse (d.L n) m τ (d.hL₀ n) hm hτ (A 0 n)) := by
  subst τ
  rfl

private theorem rareOrdinaryCorrection_congr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    rareEuclideanCorrection ha = rareEuclideanCorrection hb := by
  subst b
  rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
theorem exists_positiveThreshold_contradiction_on_selected_scales
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
      (d : RareRayleighScales) (U : ∀ j n, ScreeningPotentialSection (Ω n)) (ω : ∀ n, Ω n)
      (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (hTalenti : TalentiSharpSobolev4) (h : EuclideanRealL2)
      {κ z c v : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hz : 0 < z) (hz₁ : z ≤ 1) (hc : 0 ≤ c) (hv : 0 ≤ v),
      let r (n : ℕ) := (d.L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (d.hL₀ n).out
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) ((U 0 n).operator (ω n))
      (∀ n, d.τ 0 n = (r n)^2) →
      (∀ n, physicalScreeningGapAt m hm (Real.sqrt_pos.2 (d.hτ₀ 0 n)) δ ((U 0 n).operator (ω n))) →
      (∀ f g, Tendsto (fun n ↦ ⟪f,d.centeredInverse hm (fun j n ↦ (U j n).operator (ω n)) 0 n g⟫_ℝ)
        atTop (𝓝 ⟪f,R g⟫_ℝ)) →
      ‖h‖ ≤ Real.sqrt (2*(c*z^2)*v) →
      Real.sqrt (2*c*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
      B*Real.sqrt (2*c*v) < 1 →
      (∀ f : RareWeakPDETest, ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
        ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t (R f.asLp)-R f.asLp‖ ≤ C*t^β) →
      (∀ f k : RareWeakPDETest,
        ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ+⟪k.asLp,d.correction 0 (R f.asLp)⟫_ℝ -
          (∫ x,h x*(k.value x*R f.asLp x)) = ⟪k.asLp,f.asLp⟫_ℝ) →
      ∀ (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto (fun n ↦ rareCandidateLift (r n) (x n)) atTop (𝓝 x₀) →
      Tendsto (fun n ↦ rareCandidateLift (r n) (y n)) atTop (𝓝 y₀) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n) (x n) (y n)) → False := by
  obtain ⟨B,hB,hMain⟩ := exists_rareOrdinary_positiveThreshold_contradiction_of_weak_equations hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ d U ω R hTalenti h κ z c v hκ hκ₁ hz hz₁ hc hv r hr V hFinal hGap hLim hh hSob hBudget
    hRate hEq x y x₀ y₀ zₙ eₙ hx hy hzₙ he hObs
  let A (n : ℕ) : ScreeningPotentialSection Unit := (U 0 n).reindex (fun _ ↦ ω n) measurable_const
  have hGap₀ (n : ℕ) : physicalScreeningGapAt m hm (hr n) δ ((A n).operator ()) := by
    have hr' : Real.sqrt (d.τ 0 n) = r n := by rw [hFinal n,Real.sqrt_sq (hr n).le]
    exact (physicalScreeningGapAt_congr_radius hm hr' _).1 (hGap n)
  have hT (f g : EuclideanRealL2) : Tendsto (fun n ↦ ⟪f,
      @rareCenteredRealize (d.L n) (d.hL₀ n)
        (@rareScaledScreenedInverse (d.L n) m ((r n)^2) (d.hL₀ n) hm (pow_pos (hr n) 2)
          ((A n).operator ())) g⟫_ℝ) atTop (𝓝 ⟪f,R g⟫_ℝ) := by
    refine (hLim f g).congr fun n ↦ ?_
    rw [d.centeredInverse_at_final_time hm _ n (pow_pos (hr n) 2) (hFinal n)]
    rfl
  have hS : Real.sqrt (2*(c*z^2)*v) ≤ Real.sqrt (2*c*v) := by
    apply Real.sqrt_le_sqrt
    have hZ : z^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hz.le hz₁ 2
    have ht := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*c*v by positivity)
    nlinarith only [ht]
  have hN := hh.trans hS
  have hSmall : Real.sqrt (∫ x,(h x)^2) ≤ (1-κ)*Real.sqrt sobolevSq := by
    rw [← realL2_norm_sq_eq_integral h,Real.sqrt_sq (norm_nonneg _)]
    exact hN.trans (hSob.trans (min_le_right _ _))
  have hSize : ‖h‖ ≤ M := hN.trans (hSob.trans (min_le_left _ _))
  have hCorr : d.correction 0 = rareEuclideanCorrection zero_lt_one := by
    have hη : (d.η 0)^2 = 1 := by rw [d.eta_zero_eq_one_of_final_time hFinal,one_pow]
    exact rareOrdinaryCorrection_congr _ _ hη
  have hEq' (f k : RareWeakPDETest) := hEq f k
  simp only [hCorr,← mul_assoc] at hEq'
  refine hMain d.L d.hL₀ d.hL A (fun _ ↦ ()) hGap₀ R hT hTalenti h hκ hκ₁ hz hc hv hSmall hSize hh hBudget
    hRate hEq' (fun n ↦ rareCandidateLift (r n) (x n)) (fun n ↦ rareCandidateLift (r n) (y n))
    x₀ y₀ zₙ eₙ hx hy hzₙ he ?_
  filter_upwards [hObs] with n hn
  have hx' : rareRoughCellProjection (r n) 0 (rareCandidateLift (r n) (x n)) = x n := by
    simpa only [sub_zero] using rareRoughCellProjection_lift (hr n) 0 (x n)
  have hy' : rareRoughCellProjection (r n) 0 (rareCandidateLift (r n) (y n)) = y n := by
    simpa only [sub_zero] using rareRoughCellProjection_lift (hr n) 0 (y n)
  rw [hx',hy']
  exact hn

end RareRayleighScales
end FixedMass
