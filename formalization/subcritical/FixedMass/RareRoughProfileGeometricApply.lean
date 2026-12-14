import FixedMass.RareRoughProfileHeatRate
import FixedMass.RareRoughProfileExteriorTail
import FixedMass.RareEuclideanHeatWeighted

/-! The selected smoothed operator applied to the inverse image has
the local L² size and the exterior tail used in the heat-band limit. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 4800000 in
theorem exists_rareRoughProfile_geometric_apply
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (hη₁ : ∀ j, η j ≤ 1)
    {P q α ω M Cpoly Ckernel γ β W : ℝ} (hP : 0 < P) (hq : 0 < q) (hq₁ : q < 1)
    (hScale : ∀ j, P*q^j ≤ η j)
    (hα : α < 1) (hω : 0 ≤ ω) (hω' : ω ≤ 1) (hM : 0 ≤ M)
    (hCpoly : 0 ≤ Cpoly) (hCkernel : 0 ≤ Ckernel) (hβ : 0 < β) (hγ : β < γ) (hW : 0 ≤ W)
    (T : ℕ → Coordinates 4 × Coordinates 4 → ℂ) (u : EuclideanRealL2)
    (hT : ∀ j, Measurable (T j))
    (hMor : ∀ (x : Coordinates 4) {d : ℝ}, 0 < d →
      (∫ y in closedBall x d, u y ^ (2:ℕ)) ≤ M*d^(2*ω))
    (hExpI : Integrable (fun y : Coordinates 4 ↦ (Real.exp (β*‖y‖)*u y)^2))
    (hExpNorm : (∫ y : Coordinates 4,(Real.exp (β*‖y‖)*u y)^2) ≤ W^2)
    (hDecay : ∀ j x y, ‖T j (x,y)‖ ≤ Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist x y/η j))))
    (hPoly : ∀ (j : ℕ), ∀ Q : Finset (Fin 4 → ℤ),
      let R := ((j:ℝ)+1)^2+η j
      let F x y := (η j)^6*(1+dist x y/η j)^16*‖T j (x,y)‖
      (∀ i ∈ Q, ‖rareRoughLatticePoint (η j) i‖ ≤ R) →
      (∑ i ∈ Q, (rareRoughCellLimitSupremum (η j) F (rareRoughLatticePoint (η j) i))^2) ≤
        Cpoly*(physicalRoughPolyLog (η j) R)^4) :
    ∃ (v : ℕ → EuclideanRealL2) (B : ℝ), 0 ≤ B ∧
      (∀ j, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
        v j x = (∫ y,T j (x,y)*(rareEuclideanHeatFn ((1-α)*(η j)^2) u y:ℂ)).re) ∧
      ∀ j, ‖v j‖ ≤ B*((j:ℝ)+1)^4*((η j)^ω/(η j)^2) := by
  have hγ₀ : 0 < γ := hβ.trans hγ
  obtain ⟨A,hA,hInt⟩ := exists_rareRoughProfile_exp_row_integral_le hγ₀
  let t (j : ℕ) := (1-α)*(η j)^2
  have ht (j : ℕ) : 0 < t j := mul_pos (sub_pos.mpr hα) (sq_pos_of_pos (hη j))
  have ht₁ (j : ℕ) : t j ≤ 1-α := mul_le_of_le_one_right (sub_nonneg.mpr hα.le)
    (pow_le_one₀ (hη j).le (hη₁ j))
  let f (j : ℕ) (y : Coordinates 4) := rareEuclideanHeatFn (t j) u y
  let G (j : ℕ) (x : Coordinates 4) := ∫ y,T j (x,y)*(f j y:ℂ)
  have hMeas (j : ℕ) : Measurable (G j) :=
    ((hT j).mul ((Complex.continuous_ofReal.measurable.comp (rareEuclideanHeatFn_measurable (t j) u)).comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hI (j : ℕ) : Integrable (fun x ↦ ‖G j x‖^2) := by
    let k (z : Coordinates 4 × Coordinates 4) := Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist z.1 z.2/η j)))
    let D := Ckernel*(η j)⁻¹^6
    let K := D*A*(η j)^4+1
    have hK : 0 < K := by dsimp only [K,D]; positivity
    have hk : Measurable k := by unfold k; fun_prop
    have hD (z : Coordinates 4 × Coordinates 4) : k z ≤ D :=
      mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ₀.le (div_nonneg dist_nonneg (hη j).le))))
    have hRow (x : Coordinates 4) : (∫ y,k (x,y)) ≤ K := by
      change (∫ y,D*Real.exp (-(γ*(dist x y/η j)))) ≤ K
      rw [integral_const_mul]
      exact ((mul_le_mul_of_nonneg_left (hInt (hη j) x).2 (by positivity)).trans_eq (mul_assoc _ _ _).symm).trans
        (le_add_of_nonneg_right zero_le_one)
    have hCol (y : Coordinates 4) : (∫ x,k (x,y)) ≤ K := by simpa only [k,dist_comm] using hRow y
    have hRowI (x : Coordinates 4) : Integrable (fun y ↦ k (x,y)) := ((hInt (hη j) x).1.const_mul D)
    have hColI (y : Coordinates 4) : Integrable (fun x ↦ k (x,y)) := by simpa only [k,dist_comm] using hRowI y
    have hfm : Measurable (f j) := rareEuclideanHeatFn_measurable (t j) u
    have hfI : Integrable (fun y ↦ (f j y)^2) := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mp
      (rareEuclideanHeatFn_memLp (ht j) u)
    exact (integral_sq_apply_complex_kernel_le_of_schur (hT j) hk (fun z ↦ hDecay j z.1 z.2)
      hD hK hRowI (.of_forall hColI) hRow (.of_forall hCol) hfm hfI).2.1
  have hMem (j : ℕ) : MemLp (fun x ↦ (G j x).re) 2 volume := by
    refine (memLp_two_iff_integrable_sq (Complex.continuous_re.measurable.comp (hMeas j)).aestronglyMeasurable).mpr
      ((hI j).mono' ((Complex.continuous_re.measurable.comp (hMeas j)).pow_const 2).aestronglyMeasurable
        (.of_forall fun x ↦ ?_))
    change ‖((G j x).re)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs ((G j x).re)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  let v (j : ℕ) : EuclideanRealL2 := (hMem j).toLp (fun x ↦ (G j x).re)
  have hv (j : ℕ) : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), v j x = (G j x).re := (hMem j).coeFn_toLp
  obtain ⟨D,hD,hTail⟩ := exists_rareRoughProfile_exterior_tail_of_weighted_input hβ hγ
  let B₀ := 4*Real.exp (2*β^2*(1-α))
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  let Ctail := D*Ckernel*(B₀*W)
  have hCtail : 0 ≤ Ctail := by dsimp only [Ctail]; positivity
  have hTail' (j : ℕ) :
      (∫ x in (closedBall (0:Coordinates 4) (((j:ℝ)+1)^2))ᶜ, (v j x)^2) ≤
        (Ctail*Real.exp (-(β*((j:ℝ)+1)^2))/(η j)^2)^2 := by
    obtain ⟨hfi,hfB⟩ := rareEuclideanHeatFn_weighted_sq_le hβ.le (ht j) (ht₁ j) u hExpI
    have hfB' := hfB.trans ((mul_le_mul_of_nonneg_left hExpNorm (sq_nonneg B₀)).trans_eq (mul_pow _ _ _).symm)
    exact hTail (hη j) (hη₁ j) hCkernel (mul_nonneg hB₀ hW) (T j) (f j) (v j) (hT j)
      (rareEuclideanHeatFn_measurable (t j) u) (hDecay j) (hv j) hfi hfB' _
  have hEnvelope (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y, (η j)^6*(1+dist x y/η j)^16*‖T j (x,y)‖ ≤ K := by
    refine ⟨Ckernel*(max 1 (16/γ))^16,by positivity,?_⟩
    intro x y
    refine (mul_le_mul_of_nonneg_left (hDecay j x y) (by positivity)).trans ?_
    have he : (η j)^6*(1+dist x y/η j)^16*(Ckernel*(η j)⁻¹^6*Real.exp (-(γ*(dist x y/η j)))) =
        Ckernel*((1+dist x y/η j)^16*Real.exp (-(γ*(dist x y/η j)))) := by
      field_simp [(hη j).ne']
      <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (rareRoughProfile_poly_mul_exp_le hγ₀ (div_nonneg dist_nonneg (hη j).le)) hCkernel
  obtain ⟨B,hB,hNorm⟩ := exists_rareRoughProfile_geometric_product_bound η hη hη₁ hP hq hq₁ hScale
    hβ hα hω hω' hM hCpoly hCtail (fun j x y ↦ T j (x,y)) u v
    (fun j x ↦ (hT j).comp (measurable_const.prodMk measurable_id)) hMor hv hEnvelope hPoly hTail'
  exact ⟨v,B,hB,hv,hNorm⟩

end FixedMass
