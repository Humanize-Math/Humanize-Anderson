import FixedMass.RareRayleighFiniteTestedEquation
import FixedMass.RareMarkedFreeSelectedRemainder
import FixedMass.RareRayleighTestedPotential
import FixedMass.RareSelectedPotentialTestPassage
import FixedMass.RareRayleighTestedLinear

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareProfileWeakEquationUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem tested_weak_equation_on_selected_profile (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α C : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
    {P Q q β Crate Cweighted : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hLower : ∀ j, P*q^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (hβ : 0 < β) (hCrate : 0 ≤ Crate) (hCweighted : 0 ≤ Cweighted) (n₀ b : ℕ)
    (f k : RareWeakPDETest) (h : EuclideanRealL2) (z : ℝ)
    (T : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hT : ∀ j, Measurable (T j))
    (hApply : ∀ j (v : EuclideanRealL2), ⇑(S j v) =ᵐ[volume] (fun x ↦ (∫ y,T j (x,y)*(v y:ℂ)).re))
    {D γ : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hDecay : ∀ j x y, ‖T j (x,y)‖ ≤ D*(d.η j)⁻¹^6*Real.exp (-(γ*(dist x y/d.η j))))
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+d.η j
      let F x y := (d.η j)^6*(1+dist x y/d.η j)^16*‖T j (x,y)‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (d.η j) i‖ ≤ R) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (d.η j) F (rareRoughLatticePoint (d.η j) i))^2) ≤
          16*C*(physicalRoughPolyLog (d.η j) R)^4) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let A (j n : ℕ) := (U j n).operator (ω n)
    let V (j n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (A j n)
    let I (j n : ℕ) := d.centeredInverse hm A j n
    let u := R b f.asLp
    let y (n : ℕ) := I b n f.asLp
    let E (j : ℕ) := rareEuclideanHeatAtTime (α*(d.η j)^2)
    let Wₗ := d.centeredMarkedResponse hm hα A
    let Bₗ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (((d.baseline n:ℝ):ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (A j n-A b n))
    let Tₗ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (A j n))
    (∀ j n, physicalScreeningGapAt m hm (hρ j n) δ (A j n)) →
    (∀ j x y, Tendsto (fun n ↦ ⟪x,I j n y⟫_ℝ) atTop (𝓝 ⟪x,R j y⟫_ℝ)) →
    (∀ j x y, Tendsto (fun n ↦ ⟪x,(I j n*I j n) y⟫_ℝ) atTop (𝓝 ⟪x,R₂ j y⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ ρ j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ j n))) (ρ j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    (∀ j, Tendsto (fun n ↦ Tₗ j n k.asLp) atTop (𝓝 (S j k.asLp))) →
    (∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ Crate*t^β) →
    (∀ (j : ℕ) (w : EuclideanRealL2) (v : Coordinates 4 → ℝ) (M : ℝ),
      Continuous v → HasCompactSupport v → ⇑w =ᵐ[volume] v → 0 ≤ M →
      (∀ x, (1+‖x‖)^12*‖v x‖ ≤ M) →
      ‖⟪S j k.asLp,w⟫_ℝ-(∫ x,h x*(E j k.asLp x*E j w x))‖ ≤
        Cweighted*(d.η j)^2*((j:ℝ)+1)^n₀*M) →
    Tendsto (fun p : ℕ × ℕ ↦ ⟪Wₗ p k.asLp,Bₗ p.1 p.2 (y p.2)⟫_ℝ) rareIteratedLimit (𝓝 z) →
    ⟪k.negativeLaplacianAsLp,u⟫_ℝ + ⟪k.asLp,d.correction b u⟫_ℝ -
      (∫ x,h x*(k.value x*u x)) + z = ⟪k.asLp,f.asLp⟫_ℝ := by
  intro r ρ hρ A V I u y E Wₗ Bₗ Tₗ hGap hR hR₂ hGrid hWindow hStrong hRate hApprox hAdd
  have hEq := d.eventually_centered_exact_finite_tested_equation hm hδ hα hα' U ω hGap b f k
  obtain ⟨_,hCorr,hSource,hLap⟩ := d.centeredInverse_tested_linear_limits_scaled_smoothing hm hδ hα
    U ω b (hGap b) (R b) f k (hR b)
  have hFree := d.tendsto_centeredMarked_free_remainder_on_selected_family hm hδ hα hC U ω R R₂ N hN
    hP hQ hq hq₁ hLower hUpper b f k hGap hR hR₂ hGrid hWindow
  have hPotential := tendsto_rarePotential_test_pairing_on_selected_profiles d.η d.hη₀ d.hη₁ d.hη
    hP hQ hq hq₁ hLower hUpper hα hα' hβ hCrate (mul_nonneg (by norm_num) hC) hD hγ hCweighted
    n₀ T S hT hApply hDecay hPoly u h k hRate hApprox
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (d.s b) (d.hs b)).subset_closedBall (0 : ℝ)
  have hKn (n : ℕ) : d.s b n ≤ K := by
    have hh := hK (mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos b n).le] at hh
    exact hh
  have hK₀ : 0 ≤ K := (d.s_pos b 0).le.trans (hKn 0)
  let B := (K/δ)*‖f.asLp‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hY (n : ℕ) : ‖y n‖ ≤ B := by
    have hGap' (w : UnitTorusDomain) : (δ/d.τ b n)*‖(w : UnitTorusL2)‖^2 ≤
        (⟪(w : UnitTorusL2),screenedOperator m (d.τ b n) hm (d.hτ₀ b n) (A b n) w⟫_ℂ).re := by
      simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ b n).le] using hGap b n w
    have hh := d.centeredInverse_norm_le hm hδ A b n ((U b n).operator_inner_symmetric (ω n)) hGap'
    exact ((I b n).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hh.trans (div_le_div_of_nonneg_right (hKn n) hδ.le)) (norm_nonneg _))
  obtain ⟨M₀,hM₀⟩ := f.compact.isBounded.subset_closedBall (0 : Coordinates 4)
  have hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall 0 (max 0 M₀) → f.asLp x = 0 := by
    have hAE : ⇑f.asLp =ᵐ[(volume : Measure (Coordinates 4))] f.value := MemLp.coeFn_toLp _
    filter_upwards [hAE] with x hx hOut
    rw [hx]
    by_contra hn
    exact hOut (closedBall_subset_closedBall (le_max_right _ _) (hM₀ (subset_tsupport _ hn)))
  have hTight := d.centeredInverse_tight_of_supported_source hm hδ U ω b (.of_forall (hGap b)) f.asLp
    (le_max_left _ _) hf
  have hV := d.tendsto_centered_smoothedPotential_tested_inner hm hα hα' U ω S
    y u k.asLp hB hY (fun q' ↦ hR b q' f.asLp) hTight hStrong _ hPotential
  have hRight := ((hSource.sub hAdd).add hV).add hFree
  rw [add_zero] at hRight
  have hSigned := tendsto_nhds_unique (hLap.add hCorr) (hRight.congr' (hEq.mono fun _ he ↦ he.symm))
  linarith only [hSigned]

end RareRayleighScales
end FixedMass
