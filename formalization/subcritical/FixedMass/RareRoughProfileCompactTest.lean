import FixedMass.RareRoughProfileTestBound
import FixedMass.RareRoughProfileExteriorTail
import FixedMass.RareWeakLimitTesting

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3200000 in
theorem exists_rareRoughProfile_compact_test_bound
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1) {P q Cpoly Ckernel γ : ℝ}
    (hP : 0 < P) (hq : 0 < q) (hq₁ : q < 1) (hScale : ∀ j, P*q^j ≤ η j)
    (hCpoly : 0 ≤ Cpoly) (hCkernel : 0 ≤ Ckernel) (hγ : 0 < γ)
    (T : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (S : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (hT : ∀ j, Measurable (T j))
    (hApply : ∀ j (k : EuclideanRealL2), ⇑(S j k) =ᵐ[volume] (fun x ↦ (∫ y,T j (x,y)*(k y:ℂ)).re))
    (hDecay : ∀ j x y, ‖T j (x,y)‖ ≤ Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist x y/η j))))
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+η j
      let F x y := (η j)^6*(1+dist x y/η j)^16*‖T j (x,y)‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (η j) i‖ ≤ R) →
        (∑ i ∈ Q, (rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i))^2) ≤
          Cpoly*(physicalRoughPolyLog (η j) R)^4)
    (k : RareWeakPDETest) :
    ∃ B ≥ 0, ∀ j, ‖S j k.asLp‖ ≤ B*((j:ℝ)+1)^4 := by
  let β := γ/2
  have hβ : 0 < β := half_pos hγ
  have hβγ : β < γ := half_lt_self hγ
  let k₀ := k.value
  let v (j : ℕ) := S j k.asLp
  have hKc : Continuous k₀ := k.smooth.continuous
  obtain ⟨M,hM⟩ := k.compact.exists_bound_of_continuous hKc
  have hM₀ : 0 ≤ M := (norm_nonneg (k₀ 0)).trans (hM 0)
  have hk : ⇑k.asLp =ᵐ[volume] k₀ := MemLp.coeFn_toLp _
  have hv (j : ℕ) : ⇑(v j) =ᵐ[volume] (fun x ↦ (∫ y,T j (x,y)*(k₀ y:ℂ)).re) := by
    refine (hApply j k.asLp).trans (.of_forall fun x ↦ congrArg Complex.re ?_)
    exact integral_congr_ae (hk.mono fun y hy ↦ congrArg (fun z : ℝ ↦ T j (x,y)*(z:ℂ)) hy)
  let a (x : Coordinates 4) := (Real.exp (β*‖x‖)*k₀ x)^2
  have ha : Continuous a := by
    dsimp only [a]
    fun_prop
  have haC : HasCompactSupport a := by
    apply k.compact.mono
    intro x hx hK₀
    exact hx (by dsimp only [a,k₀]; rw [hK₀,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)])
  have hI : Integrable a := ha.integrable_of_hasCompactSupport haC
  let W := Real.sqrt (∫ x,a x)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWN : (∫ x,a x) ≤ W^2 := (Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)).ge
  obtain ⟨D,hD,hTail⟩ := exists_rareRoughProfile_exterior_tail_of_weighted_input hβ hβγ
  let Ctail := D*Ckernel*W
  have hCtail : 0 ≤ Ctail := by dsimp only [Ctail]; positivity
  have hTail' (j : ℕ) := hTail (hη j) (hη₁ j) hCkernel hW
    (T j) k₀ (v j) (hT j) hKc.measurable (hDecay j) (hv j) hI hWN (((j:ℝ)+1)^2)
  have hEnv (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y, (η j)^6*(1+dist x y/η j)^16*‖T j (x,y)‖ ≤ K := by
    let A := Ckernel*(max 1 (16/γ))^16
    refine ⟨A,by dsimp only [A]; positivity,?_⟩
    intro x y
    refine (mul_le_mul_of_nonneg_left (hDecay j x y) (by positivity)).trans ?_
    have he : (η j)^6*(1+dist x y/η j)^16*
        (Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist x y/η j)))) =
        Ckernel*((1+dist x y/η j)^16*Real.exp (-(γ*(dist x y/η j)))) := by
      field_simp [(hη j).ne']
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (rareRoughProfile_poly_mul_exp_le hγ (div_nonneg dist_nonneg (hη j).le))
      hCkernel
  exact exists_rareRoughProfile_polynomial_test_bound η hη hη₁ hP hq hq₁ hScale hβ hM₀ hCpoly hCtail
    (fun j x y ↦ T j (x,y)) k₀ v (fun j x ↦ (hT j).comp (measurable_const.prodMk measurable_id))
    hKc.measurable hM hv hEnv hPoly hTail'

end FixedMass
