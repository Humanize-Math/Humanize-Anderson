import FixedMass.RarePhysicalLowLimit
import FixedMass.RareRoughProfileGeometricApply

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareGeometricLowLimitUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3500 in
theorem exists_rarePhysical_heat_rate_of_selected_profiles
    {Ω : Type*} [MeasurableSpace Ω] {m δ α B D : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (L b : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n))
    (hρ : ∀ j n, 0 < ρ j n) (hb : ∀ n, 0 < b n)
    (hL : Tendsto L atTop atTop)
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) {P Q q : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hLower : ∀ j, P*q^j ≤ η j) (hUpper : ∀ j, η j ≤ Q*q^j)
    (hMono : ∀ j, η (j+1) ≤ η j) (hRatio : ∀ j, α*(η j)^2 ≤ (η (j+1))^2)
    (hRel : ∀ j, Tendsto (fun n ↦ ρ j n/(L n)⁻¹) atTop (𝓝 (η j)))
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω) (V : ℕ → ℕ → UnitTorusOperator)
    (p : ℕ → UnitTorusDomain) (f : ℕ → UnitTorusL2) (u : EuclideanRealL2)
    (hp : ∀ n, unitTorusL2Conjugation (p n : UnitTorusL2) = p n)
    (hGap : ∀ j, ∀ᶠ n in atTop, physicalScreeningGapAt m hm (hρ j n) δ ((U j n).operator (ω n)))
    (T : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (hT : ∀ j, Measurable (T j))
    {ω₀ M Cpoly Ckernel γ β W : ℝ}
    (hω : 0 < ω₀) (hω' : ω₀ ≤ 1) (hM : 0 ≤ M) (hCpoly : 0 ≤ Cpoly) (hCkernel : 0 ≤ Ckernel)
    (hβ : 0 < β) (hγ : β < γ) (hW : 0 ≤ W)
    (hMor : ∀ (x : Coordinates 4) {d : ℝ}, 0 < d → (∫ y in closedBall x d, u y ^ (2:ℕ)) ≤ M*d^(2*ω₀))
    (hExpI : Integrable (fun y : Coordinates 4 ↦ (Real.exp (β*‖y‖)*u y)^2))
    (hExpNorm : (∫ y : Coordinates 4,(Real.exp (β*‖y‖)*u y)^2) ≤ W^2)
    (hDecay : ∀ j x y, ‖T j (x,y)‖ ≤ Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist x y/η j))))
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+η j
      let F x y := (η j)^6*(1+dist x y/η j)^16*‖T j (x,y)‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (η j) i‖ ≤ R) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i))^2) ≤
          Cpoly*(physicalRoughPolyLog (η j) R)^4) :
    let r (n : ℕ) := (L n)⁻¹
    let τ (j n : ℕ) := (ρ j n)^2
    let hτ (j n : ℕ) := pow_pos (hρ j n) 2
    let A (j n : ℕ) := (U j n).operator (ω n)
    let F (j n : ℕ) := f n - freeCorrection m (b n) hm (hb n) (p n) - V j n (p n)
    let X (n : ℕ) (x : Coordinates 4) := rareRoughCellProjection (r n) (0:UnitTorus) x
    let y (n : ℕ) := @rareCenteredUnitRealification (L n) (hL₀ n) (p n)
    (∀ j x z, Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (mul_pos hα (hτ j n))
      (effectivePotential (cutoffGreen m (τ j n) hm (hτ j n)) (A j n)) (X n x,X n z))
      atTop (𝓝 (T j (x,z)))) →
    (∀ n, ‖y n‖ ≤ B) →
    (∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,y n⟫_ℝ) atTop (𝓝 ⟪q,u⟫_ℝ)) →
    (∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (∫ x in (closedBall 0 R)ᶜ, y n x ^ (2 : ℕ)) < ε^2) →
    (∀ j, ∀ᶠ n in atTop, screenedOperator m (b n) hm (hb n) (A j n - V j n) (p n) = f n) →
    (∀ j, ∀ᶠ n in atTop, ‖F j n‖ ≤ (L n)^2*(D*(η j)^(ω₀-2))) →
    ∃ C ≥ 0, ∀ t : ℝ, 0 < t → ‖rareEuclideanHeatAtTime t u-u‖ ≤ C*t^(ω₀/4) := by
  intro r τ hτ A F X y hK hy hWeak hTight hEq hF
  obtain ⟨v,C,hC,hv,hvNorm⟩ := exists_rareRoughProfile_geometric_apply η hη hη₁
    hP hq hq₁ hLower hα' hω.le hω' hM hCpoly hCkernel hβ hγ hW T u hT hMor hExpI hExpNorm hDecay hPoly
  apply exists_rareHeatRate_of_rough_product_norm η hη u v hP hQ hq hq₁ hLower hUpper hMono hα.le hRatio
    hω hC (div_nonneg hD hδ.le) hvNorm
  intro j
  obtain ⟨w,hw,hBand⟩ := exists_rarePhysical_heatBand_bound hm hδ hα hα' (hη j) hB
    (mul_nonneg hD (Real.rpow_nonneg (hη j).le _)) L (ρ j) b hL₀ (hρ j) hb hL (hRel j)
    (U j) ω (V j) p f u hp (hGap j) (fun x z ↦ T j (x,z)) (hK j) hy hWeak hTight (hEq j) (hF j)
  have he : w = v j := Lp.ext (hw.trans (Filter.EventuallyEq.symm (hv j)))
  rw [he] at hBand
  refine hBand.trans_eq ?_
  congr 1
  have hηPow : (η j)^2*(η j)^(ω₀-2) = (η j)^ω₀ := by
    rw [← Real.rpow_natCast (η j) 2,← Real.rpow_add (hη j)]
    congr 1
    push_cast
    ring
  calc
    (η j)^2*(D*(η j)^(ω₀-2)/δ) = (D/δ)*((η j)^2*(η j)^(ω₀-2)) := by ring
    _ = _ := by rw [hηPow]

end FixedMass
