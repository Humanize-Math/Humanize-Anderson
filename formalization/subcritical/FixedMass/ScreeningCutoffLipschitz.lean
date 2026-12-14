import FixedMass.ScreeningPeriodicGrid
import FixedMass.ScreeningSquarePartition

/-! Coordinate derivative bounds and the metric cutoff variation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem unitCutoffJet_one_projection (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) (x : Coordinates 4) (i : Fin 4) :
    unitCutoffJet F i 1 (torusProjection4 1 x) =
      fderiv ℝ (fun v => F (torusProjection4 1 v)) x (Pi.single i (1 : ℝ)) := by
  let y := torusRepresentative4 1 (torusProjection4 1 x)
  let d : Coordinates 4 := Pi.single i (1 : ℝ)
  have hy : torusProjection4 1 y = torusProjection4 1 x := torusProjection4_representative 1 _
  have hFun : (fun t : ℝ => F (torusProjection4 1 (x + t • d))) =
      fun t => F (torusProjection4 1 (y + t • d)) := by
    funext t
    congr 1
    funext j
    change ((x j + (t • d) j : ℝ) : AddCircle (1 : ℝ)) = ((y j + (t • d) j : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, AddCircle.coe_add,
      show (y j : AddCircle (1 : ℝ)) = (x j : AddCircle (1 : ℝ)) from congrFun hy j]
  have hD₁ := smoothDirectionalJet_hasDerivAt d x hF 0 0
  have hD₂ := smoothDirectionalJet_hasDerivAt d y hF 0 0
  simp only [smoothDirectionalJet, zero_smul, add_zero] at hD₁ hD₂
  rw [hFun] at hD₁
  exact hD₂.unique hD₁

theorem norm_unitTorusCutoff_sub_le_of_jet_bound (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))) {M : ℝ} (hM : 0 ≤ M)
    (hJet : ∀ i x, ‖unitCutoffJet F i 1 x‖ ≤ M) (x y : UnitTorus) :
    ‖F x - F y‖ ≤ (4 * M) * dist x y := by
  let f (z : Coordinates 4) := F (torusProjection4 1 z)
  have hBound (z : Coordinates 4) : ‖fderiv ℝ f z‖ ≤ 4 * M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hV : v = ∑ j : Fin 4, v j • (Pi.single j (1 : ℝ) : Coordinates 4) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, Finset.sum_ite_eq', eq_comm]
    have hv (j : Fin 4) : ‖v j‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg v)).1 le_rfl j
    have hD (j : Fin 4) : ‖fderiv ℝ f z (Pi.single j (1 : ℝ))‖ ≤ M := by
      rw [← unitCutoffJet_one_projection F hF z j]
      exact hJet _ _
    calc
      _ = ‖∑ j : Fin 4, v j • fderiv ℝ f z (Pi.single j (1 : ℝ))‖ := by
        conv_lhs => rw [hV]
        simp only [map_sum, map_smul]
      _ ≤ ∑ j : Fin 4, ‖v j • fderiv ℝ f z (Pi.single j (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, ‖v‖ * M := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact mul_le_mul (hv j) (hD j) (norm_nonneg _) (norm_nonneg _)
      _ = 4 * M * ‖v‖ := by simp; ring
  obtain ⟨a,b,ha,hb,hDist⟩ := exists_balanced_unitTorus_lift y x
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := 4 * M)
    (fun z _ => hF.differentiable (by simp) z) (fun z _ => hBound z)
      convex_univ (Set.mem_univ a) (Set.mem_univ b)
  change ‖F (torusProjection4 1 b) - F (torusProjection4 1 a)‖ ≤ _ at h
  rw [ha,hb] at h
  exact h.trans (mul_le_mul_of_nonneg_left hDist (by positivity))

private theorem lipschitz_unitTorusProjection : LipschitzWith 1 (torusProjection4 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro j
  change dist ((x j : ℝ) : AddCircle (1 : ℝ)) ((y j : ℝ) : AddCircle (1 : ℝ)) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have hNorm : ‖((x j - y j : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖x j - y j‖ := QuotientAddGroup.norm_mk_le_norm
  exact hNorm.trans (by rw [← dist_eq_norm]; exact (dist_pi_le_iff dist_nonneg).1 le_rfl j)

/-- Squared metric variation controls the sum of the four normalized
coordinate jet energies. -/
theorem screeningPartition_jet_square_le_of_variation {J : Type*} [Fintype J]
    (χ : J → C(UnitTorus, ℂ)) (hχ : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x)))
    {C : ℝ} (hC : 0 ≤ C)
    (hDiff : ∀ x y : UnitTorus, ∑ j, ‖χ j x - χ j y‖ ^ 2 ≤ C * dist x y ^ 2) (x : UnitTorus) :
    ∑ j, ∑ i : Fin 4, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 ≤ 4 * C := by
  let V (z : UnitTorus) : EuclideanSpace ℂ J := (WithLp.equiv 2 (J → ℂ)).symm (fun j => χ j z)
  let L : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg C⟩
  have hV : LipschitzWith L V := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    change Real.sqrt (∑ j, ‖χ j z - χ j w‖ ^ 2) ≤ Real.sqrt C * dist z w
    rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg), mul_pow, Real.sq_sqrt hC]
    exact hDiff z w
  let H := V ∘ torusProjection4 1
  have hSmooth : ContDiff ℝ ∞ H := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℂ)
    exact e.symm.contDiff.comp (contDiff_pi.2 hχ)
  have hHL : LipschitzWith L H := by simpa only [mul_one] using hV.comp lipschitz_unitTorusProjection
  let z := torusRepresentative4 1 x
  have hz : torusProjection4 1 z = x := torusProjection4_representative 1 x
  have hOp : ‖fderiv ℝ H z‖ ≤ Real.sqrt C := norm_fderiv_le_of_lipschitz ℝ hHL
  have hJets (i : Fin 4) : ∑ j, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 ≤ C := by
    let d : Coordinates 4 := Pi.single i (1 : ℝ)
    have hN : ‖d‖ = 1 := by simpa only [d, Pi.norm_single, norm_one]
    have hDeriv := ((hSmooth.differentiable (by simp) z).hasFDerivAt : HasFDerivAt H (fderiv ℝ H z) z)
    have hCoord (j : J) : fderiv ℝ H z d j = unitCutoffJet (χ j) i 1 x := by
      let E := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : J => ℂ) j
      have h := E.hasFDerivAt.comp z hDeriv
      have h' : HasFDerivAt (fun v : Coordinates 4 => χ j (torusProjection4 1 v)) (E.comp (fderiv ℝ H z)) z := h
      rw [← hz, unitCutoffJet_one_projection (χ j) (hχ j), h'.fderiv]
      rfl
    have h := ((fderiv ℝ H z).le_opNorm d).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg d))
    rw [hN, mul_one] at h
    have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt hC] at hSq
    simpa only [hCoord] using hSq
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hJets i)).trans_eq (by simp)

end FixedMass
