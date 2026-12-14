import FixedMass.RareGeometricLowLimit
import FixedMass.RareRayleighRoughFamily
import FixedMass.RareRescaledDomainSolution
import FixedMass.RareCenteredGraphPairing
import FixedMass.RareWeakLocalMass
import FixedMass.RareRayleighInverseTight

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareActualHeatUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3500 in
theorem exists_centeredInverse_heat_rate_of_actual_added_morrey (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α C : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n) (b : ℕ)
    {P Q q a M D : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hLower : ∀ j, P*q^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q*q^j)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (f : RareWeakPDETest) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let W (j n : ℕ) := (U j n).operator (ω n)
    let V (j n : ℕ) := effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (W j n)
    let I (j n : ℕ) := d.centeredInverse hm W j n
    let u := R b f.asLp
    let y (n : ℕ) := I b n f.asLp
    let A (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
      ((((d.L n)^2 : ℝ)⁻¹ : ℂ) • @rareTransportOperator (d.L n) (d.hL₀ n) (W j n-W b n))
    (∀ j n, physicalScreeningGapAt m hm (hρ j n) δ (W j n)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
    (∀ j f g, Tendsto (fun n ↦ ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
    (∀ j n, 1/(N j n:ℝ) ≤ ρ j n) →
    (∀ j M, 1 ≤ M → ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (ρ j n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ j n))) (ρ j n)
          (V j n) (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M)^4) →
    (∀ (x : Coordinates 4) {s : ℝ}, 0 < s → (∫ z in closedBall x s, (u z)^2) ≤ M*s^(2*a)) →
    (∀ j, ∀ᶠ n in atTop, ‖A j n (y n)‖ ≤ D*(d.η j)^(a-2)) →
    ∃ B ≥ 0, ∀ t > 0, ‖rareEuclideanHeatAtTime t u-u‖ ≤ B*t^(a/4) := by
  intro r ρ hρ W V I u y A hGap hR hR₂ hGrid hWindow hMor hAdded
  obtain ⟨T,S,Ckernel,γ,hCkernel,hγ,hTm,hK,hS,hSLim,hDecay,hPoly⟩ :=
    d.exists_selected_rareRoughProfile_family hm hδ hα hC U ω R R₂ N hN hGap hR hR₂ hGrid hWindow
  have hGap' (j n : ℕ) (p : UnitTorusDomain) : (δ/d.τ j n)*‖(p : UnitTorusL2)‖^2 ≤
      (⟪(p : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (W j n) p⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n p
  have hGraph (n : ℕ) := @exists_rare_rescaled_screened_domain_solution (d.L n) (d.hL₀ n) m
    (d.τ b n) δ hm (d.hτ₀ b n) hδ (W b n) ((U b n).operator_inner_symmetric (ω n))
    ((U b n).operator_conjugation_commutes (ω n)) (hGap' b n) f.asLp
  choose p g hpReal hpId hpN hgN hEq hBare hForce using hGraph
  let V' (j n : ℕ) := W j n - W b n
  let F (j n : ℕ) := g n - freeCorrection m (d.τ b n) hm (d.hτ₀ b n) (p n) - V' j n (p n)
  have he (n : ℕ) : @rareCenteredUnitRealification (d.L n) (d.hL₀ n) (p n) = y n := hpId n
  obtain ⟨K,hK'⟩ := (Metric.isBounded_range_of_tendsto (d.s b) (d.hs b)).subset_closedBall (0 : ℝ)
  have hKn (n : ℕ) : d.s b n ≤ K := by
    have hh := hK' (mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos b n).le] at hh
    exact hh
  let C₀ := (1+δ⁻¹)*‖f.asLp‖
  let B := (K/δ)*‖f.asLp‖
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; exact mul_nonneg (div_nonneg ((d.s_pos b 0).le.trans (hKn 0)) hδ.le) (norm_nonneg _)
  have hy (n : ℕ) : ‖y n‖ ≤ B := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    rw [← he n]
    exact (rareCenteredUnitRealification_norm_le (d.L n) (p n)).trans ((hpN n).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hKn n) hδ.le) (norm_nonneg _)))
  have hWeak (q : EuclideanRealL2) : Tendsto (fun n ↦ ⟪q,y n⟫_ℝ) atTop (𝓝 ⟪q,u⟫_ℝ) := hR b q f.asLp
  obtain ⟨M₀,hM₀⟩ := f.compact.isBounded.subset_closedBall (0 : Coordinates 4)
  have hf : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∉ closedBall 0 (max 0 M₀) → f.asLp x = 0 := by
    have hAE : ⇑f.asLp =ᵐ[(volume : Measure (Coordinates 4))] f.value := MemLp.coeFn_toLp _
    filter_upwards [hAE] with x hx hOut
    rw [hx]
    by_contra hn
    exact hOut (closedBall_subset_closedBall (le_max_right _ _) (hM₀ (subset_tsupport _ hn)))
  have hTight := d.centeredInverse_tight_of_supported_source hm hδ U ω b (.of_forall (hGap b)) f.asLp
    (le_max_left _ _) hf
  obtain ⟨E,c,hE,hc,hTail⟩ := d.exists_centeredInverse_exp_tail_of_supported_source hm hδ U ω b
    (.of_forall (hGap b)) f.asLp (le_max_left _ _) hf
  let β := min γ c/2
  have hβ : 0 < β := half_pos (lt_min hγ hc)
  have hβγ : β < γ := (half_lt_self (lt_min hγ hc)).trans_le (min_le_left _ _)
  have hβc : β < c := (half_lt_self (lt_min hγ hc)).trans_le (min_le_right _ _)
  have hExp := exists_rare_weightedL2_of_weak_exponential_tail hWeak hE hβ.le hβc hTail
  let w := Real.sqrt (∫ x, (Real.exp (β*‖x‖)*u x)^2)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hwN : (∫ x, (Real.exp (β*‖x‖)*u x)^2) ≤ w^2 :=
    (Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)).ge
  have hA (j n : ℕ) : ‖A j n (y n)‖ = ((d.L n)^2)⁻¹*‖V' j n (p n)‖ := by
    letI : Fact (0 < d.L n) := d.hL₀ n
    have hReal : unitTorusL2Conjugation (V' j n (p n)) = V' j n (p n) := by
      dsimp only [V',W]
      simp only [ContinuousLinearMap.sub_apply,map_sub,ScreeningPotentialSection.operator_conjugation_commutes,hpReal n]
    dsimp only [A]
    rw [← Complex.ofReal_inv]
    let c : ℝ := ((d.L n)^2)⁻¹
    change ‖rareCenteredRealize ((c : ℂ) • rareTransportOperator (d.L n) (V' j n)) (y n)‖ =
      c*‖V' j n (p n)‖
    rw [← he n,rareCenteredScale_apply (d.L n) (V' j n) (p n) (hpReal n) c,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      rareCenteredUnitRealification_norm_eq (d.L n) _ hReal]
  have hFn (j : ℕ) : ∀ᶠ n in atTop, ‖F j n‖ ≤ (d.L n)^2*((C₀+D)*(d.η j)^(a-2)) := by
    filter_upwards [hAdded j] with n hn
    rw [hA j n] at hn
    have hn' : ‖V' j n (p n)‖ ≤ (d.L n)^2*(D*(d.η j)^(a-2)) := by
      have hh := mul_le_mul_of_nonneg_left hn (sq_nonneg (d.L n))
      rwa [← mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos (d.hL₀ n).out).ne',one_mul] at hh
    have hηPow : 1 ≤ (d.η j)^(a-2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (d.hη₀ j) (d.hη₁ j) (by linarith only [ha₁])
    refine ((norm_sub_le _ _).trans (add_le_add (hForce n) hn')).trans ?_
    have h₁ : C₀ ≤ C₀*(d.η j)^(a-2) := le_mul_of_one_le_right hC₀ hηPow
    exact (add_le_add_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) _).trans_eq (by ring)
  have hEq' (j n : ℕ) : screenedOperator m (d.τ b n) hm (d.hτ₀ b n) (W j n - V' j n) (p n) = g n := by
    rw [show W j n - V' j n = W b n by dsimp only [V']; abel]
    exact hEq n
  have hK' (j : ℕ) (x z : Coordinates 4) :
      Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (pow_pos (hρ j n) 2))
        (effectivePotential (cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2)) (W j n))
        (rareRoughCellProjection (r n) 0 x,rareRoughCellProjection (r n) 0 z)) atTop (𝓝 (T j (x,z))) := by
    refine (hK j x z).congr fun n ↦ ?_
    have hGreen : cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2) =
        cutoffGreen m (d.τ j n) hm (d.hτ₀ j n) := by
      congr 1
      exact Real.sq_sqrt (d.hτ₀ j n).le
    rw [hGreen]
  have hWindowRadius (j : ℕ) : 1 ≤ ((j:ℝ)+1)^2+d.η j :=
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) : 1 ≤ ((j:ℝ)+1)^2).trans
      (le_add_of_nonneg_right (d.hη₀ j).le)
  exact exists_rarePhysical_heat_rate_of_selected_profiles hm hδ hα hα' hB (add_nonneg hC₀ hD)
    d.L (d.τ b) ρ d.hL₀ hρ (d.hτ₀ b) d.hL d.η d.hη₀ d.hη₁ hP hQ hq hq₁ hLower hUpper hMono hRatio
    d.relativeRadius_lim U ω V' p g u hpReal (fun j ↦ .of_forall (hGap j)) T hTm ha ha₁ hM
    (mul_nonneg (by norm_num) hC) hCkernel hβ hβγ hw hMor hExp hwN hDecay
    (fun j ↦ hPoly j _ (hWindowRadius j))
    hK' (fun n ↦ by
      change ‖@rareCenteredUnitRealification (d.L n) (d.hL₀ n) (p n)‖ ≤ B
      rw [he n]
      exact hy n)
    (fun q ↦ (hWeak q).congr fun n ↦ congrArg (fun z : EuclideanRealL2 ↦ ⟪q,z⟫_ℝ) (he n).symm)
    (fun ε hε ↦ by
      obtain ⟨R,hR⟩ := hTight ε hε
      refine ⟨R,hR.mono fun n hn ↦ ?_⟩
      change (∫ x in (closedBall (0 : Coordinates 4) R)ᶜ,
        ((@rareCenteredUnitRealification (d.L n) (d.hL₀ n) (p n)) x)^2) < ε^2
      rw [he n]
      exact hn)
    (fun j ↦ .of_forall (hEq' j)) hFn

end RareRayleighScales
end FixedMass
