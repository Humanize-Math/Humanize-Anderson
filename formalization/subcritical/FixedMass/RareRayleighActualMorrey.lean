import FixedMass.RareRescaledDomainSolution
import FixedMass.RareRayleighEarlierRadius
import FixedMass.RareDyadicPhysicalMass
import FixedMass.RareDyadicMorreyLimit

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareActualMorreyUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_centeredInverse_morrey_uniform (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {m δ A : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hA : 1 ≤ A)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (b : ℕ)
    (hRatio : ∀ j, d.η j ≤ A*d.η (j+1))
    (hGap : ∀ j ≥ b, ∀ n, physicalScreeningGapAt m hm
      (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (hMono : ∀ j ≥ b, ∀ n x, (U b n).value (ω n,x) ≤ (U j n).value (ω n,x))
    (f u : EuclideanRealL2)
    (hWeak : ∀ k : EuclideanRealL2,
      Tendsto (fun n ↦ ⟪k,d.centeredInverse hm (fun j n ↦ (U j n).operator (ω n)) b n f⟫_ℝ)
        atTop (𝓝 ⟪k,u⟫_ℝ)) :
    let y (n : ℕ) := d.centeredInverse hm (fun j n ↦ (U j n).operator (ω n)) b n f
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 ≤ C ∧
      (∀ x : Coordinates 4, ∀ r > 0, (∫ z in closedBall x r, (u z)^2) ≤ C*r^(2*ω)) ∧
      ∀ r > 0, ∀ᶠ n in atTop, ∀ x : Coordinates 4,
        (∫ z in closedBall x r, (y n z)^2) ≤ C*r^(2*ω) := by
  intro y
  let W (j n : ℕ) := (U j n).operator (ω n)
  have hGap' (j : ℕ) (hj : b ≤ j) (n : ℕ) (v : UnitTorusDomain) :
      (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (W j n) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j hj n v
  have hGraph (n : ℕ) := @exists_rare_rescaled_screened_domain_solution (d.L n) (d.hL₀ n) m
    (d.τ b n) δ hm (d.hτ₀ b n) hδ (W b n) ((U b n).operator_inner_symmetric (ω n))
    ((U b n).operator_conjugation_commutes (ω n)) (hGap' b le_rfl n) f
  choose p g hpReal hpId hpN hgN hEq hBare hForce using hGraph
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (d.s b) (d.hs b)).subset_closedBall (0 : ℝ)
  have hKn (n : ℕ) : d.s b n ≤ K := by
    have h := hK (mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (d.s_pos b n).le] at h
    exact h
  have hK₀ : 0 ≤ K := (d.s_pos b 0).le.trans (hKn 0)
  let D := (1+δ⁻¹)*‖f‖
  let B := (K/δ)*‖f‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hpN' (n : ℕ) : ‖(p n : UnitTorusL2)‖ ≤ B :=
    (hpN n).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hKn n) hδ.le) (norm_nonneg _))
  obtain ⟨R,q,hR,hq₀,hq₁,hMass⟩ := exists_eventually_rarePhysical_dyadic_mass_transfer hm hδ
    (show 1 ≤ 4*A by linarith only [hA])
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let s := d.η b/(2*R)
  have hs : 0 < s := div_pos (d.hη₀ b) (by positivity)
  have hEarly (k : ℕ) : ∀ᶠ n in atTop, ∃ (ρ : ℝ) (hρ : 0 < ρ) (V : ScreeningPotentialSection Ω),
      R*((s*(1/2:ℝ)^(k+1))/(d.L n)) ≤ ρ ∧ ρ ≤ (4*A)*R*((s*(1/2:ℝ)^(k+1))/(d.L n)) ∧
      ρ ≤ 1 ∧ 2*Real.pi*ρ ≤ 1 ∧
      (∀ x, (U b n).value (ω n,x) ≤ V.value (ω n,x)) ∧ physicalScreeningGapAt m hm hρ δ (V.operator (ω n)) := by
    let r := s*(1/2:ℝ)^(k+1)
    have hr : 0 < r := mul_pos hs (pow_pos (by norm_num) _)
    have hrs : r ≤ s := mul_le_of_le_one_right hs.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hrη : 2*R*r ≤ d.η b := by
      refine (mul_le_mul_of_nonneg_left hrs (by positivity)).trans_eq ?_
      dsimp only [s]
      exact mul_div_cancel₀ _ (by positivity)
    obtain ⟨j,hj,hjN⟩ := d.exists_eventually_rate_comparable_earlier_radius hA hR₀ hr hrη hRatio
    exact hjN.mono fun n hn ↦ ⟨Real.sqrt (d.τ j n),Real.sqrt_pos.mpr (d.hτ₀ j n),U j n,
      hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hMono j hj n,hGap j hj n⟩
  let v (n : ℕ) := (p n : UnitTorusL2)
  let F (n : ℕ) := g n - freeCorrection m (d.τ b n) hm (d.hτ₀ b n) (p n)
  obtain ⟨M,hM,hMdyad⟩ := hMass (U b) ω d.L (fun n ↦ (d.hL₀ n).out) p F hs hB hD hpN'
    (.of_forall hForce) (.of_forall hBare) hEarly
  have hIdentity (n : ℕ) : @rareCenteredUnitRealification (d.L n) (d.hL₀ n) (v n) = y n := hpId n
  have hWeak' (k : EuclideanRealL2) : Tendsto (fun n ↦ ⟪k,@rareCenteredUnitRealification (d.L n) (d.hL₀ n) (v n)⟫_ℝ)
      atTop (𝓝 ⟪k,u⟫_ℝ) := (hWeak k).congr fun n ↦ congrArg (fun w : EuclideanRealL2 ↦ ⟪k,w⟫_ℝ) (hIdentity n).symm
  obtain ⟨a,C,ha,ha₁,hC,hU,hV⟩ := exists_rareMorrey_of_dyadic_physical_mass_uniform d.L d.hL₀ d.hL
    v u hs hM hpN' hq₀ hq₁ hWeak' hMdyad
  exact ⟨a,C,ha,ha₁,hC,hU,fun r hr ↦ (hV r hr).mono fun n hn x ↦ by
    have hh := hn x
    rwa [hIdentity n] at hh⟩

theorem exists_centeredInverse_morrey (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {m δ A : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hA : 1 ≤ A)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (b : ℕ)
    (hRatio : ∀ j, d.η j ≤ A*d.η (j+1))
    (hGap : ∀ j ≥ b, ∀ n, physicalScreeningGapAt m hm
      (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (hMono : ∀ j ≥ b, ∀ n x, (U b n).value (ω n,x) ≤ (U j n).value (ω n,x))
    (f u : EuclideanRealL2)
    (hWeak : ∀ k : EuclideanRealL2,
      Tendsto (fun n ↦ ⟪k,d.centeredInverse hm (fun j n ↦ (U j n).operator (ω n)) b n f⟫_ℝ)
        atTop (𝓝 ⟪k,u⟫_ℝ)) :
    let y (n : ℕ) := d.centeredInverse hm (fun j n ↦ (U j n).operator (ω n)) b n f
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1/2 ∧ 0 ≤ C ∧
      (∀ x : Coordinates 4, ∀ r > 0, (∫ z in closedBall x r, (u z)^2) ≤ C*r^(2*ω)) ∧
      ∀ x : Coordinates 4, ∀ r > 0, ∀ᶠ n in atTop,
        (∫ z in closedBall x r, (y n z)^2) ≤ C*r^(2*ω) := by
  intro y
  obtain ⟨a,C,ha,ha₁,hC,hU,hV⟩ := d.exists_centeredInverse_morrey_uniform hm hδ hA U ω b hRatio hGap hMono f u hWeak
  exact ⟨a,C,ha,ha₁,hC,hU,fun x r hr ↦ (hV r hr).mono fun _ hn ↦ hn x⟩

end RareRayleighScales
end FixedMass
