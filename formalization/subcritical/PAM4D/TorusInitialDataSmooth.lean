import PAM4D.TorusSmoothCoefficient
import PAM4D.TorusInitialDataPhysical

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- The physical `L²` realization of an initial profile. -/
def torusInitialDataL2 (F : C(PAMTorus L, ℂ)) : PhysicalTorusL2 L :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (PAMTorus L)) ℂ F

private theorem torusRepresentative_mem_closedCell (z : PAMTorus L) :
    torusRepresentative4 L z ∈ Icc (0 : Coordinates 4) (fun _ => L) := by
  have hz (i : Fin 4) : torusRepresentative4 L z i ∈ Ico (0 : ℝ) L := by
    simpa only [zero_add] using ((AddCircle.measurableEquivIco L 0) (z i)).property
  exact ⟨fun i => (hz i).1, fun i => (hz i).2.le⟩

private theorem torusRepresentative_projection_ae :
    (fun x => torusRepresentative4 L (torusProjection4 L x)) =ᵐ[periodMeasure4 L] id := by
  filter_upwards [ae_restrict_mem (periodCell_measurable (n := 4) (Fact.out : 0 < L))] with x hx
  rw [periodCell_eq_pi (Fact.out : 0 < L)] at hx
  funext i
  let u : Ico (0 : ℝ) (0 + L) := ⟨x i, by simpa only [zero_add] using hx i (mem_univ i)⟩
  exact congrArg Subtype.val ((AddCircle.measurableEquivIco L 0).apply_symm_apply u)

private theorem torusSmoothJet_exists_L2 (F : C(PAMTorus L, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 L x)))
    (j : Fin 4) (n : ℕ) : ∃ g : PhysicalTorusL2 L, ∀ k : Grid 4,
      (torusOperatorFourierBasis L).repr g k =
        (Complex.I * (periodicFrequency L k j : ℂ)) ^ n *
          (torusOperatorFourierBasis L).repr (torusInitialDataL2 F) k := by
  let J := smoothDirectionalJet (Pi.single j (1 : ℝ)) (fun x => F (torusProjection4 L x)) n
  let H : PAMTorus L → ℂ := fun z => J (torusRepresentative4 L z)
  have hJ : Continuous J := (smoothDirectionalJet_contDiff _ hF n).continuous
  have hH : Measurable H := hJ.measurable.comp (torusRepresentative4_measurable L)
  obtain ⟨D,hD⟩ := (torusSmooth_compactCell (Fact.out : 0 < L)).1.exists_bound_of_continuousOn hJ.continuousOn
  have hMem : MemLp H 2 (volume : Measure (PAMTorus L)) :=
    MemLp.of_bound hH.aestronglyMeasurable D (.of_forall fun z => hD _ (torusRepresentative_mem_closedCell z))
  refine ⟨hMem.toLp H, fun k => ?_⟩
  have hf : ⇑(torusInitialDataL2 F) =ᵐ[volume] F := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (volume : Measure (PAMTorus L)) F
  have heF : (∫ x : PAMTorus L, conj (torusOperatorModeFn L k x) * F x) =
      (torusOperatorFourierBasis L).repr (torusInitialDataL2 F) k := by
    rw [torusSmoothBasis_repr]
    exact integral_congr_ae (hf.symm.mono (fun _ hx => congrArg (_ * ·) hx))
  rw [torusSmoothBasis_repr, integral_congr_ae (hMem.coeFn_toLp.mono (fun _ hx => congrArg (_ * ·) hx))]
  have hM : Measurable (fun z : PAMTorus L => conj (torusOperatorModeFn L k z) * H z) :=
    ((Complex.continuous_conj.comp (torusSmoothMode_continuous k)).measurable).mul hH
  have hP := torusProjection4_measurePreserving L
  have hMove : (∫ z : PAMTorus L, conj (torusOperatorModeFn L k z) * H z) =
      ∫ x, conj (torusOperatorModeFn L k (torusProjection4 L x)) * H (torusProjection4 L x) ∂periodMeasure4 L := by
    rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hM.aestronglyMeasurable]
  rw [hMove, ← heF, ← torusSmoothDirectionalJet_spatialCoefficient F hF k j n]
  apply integral_congr_ae
  filter_upwards [torusRepresentative_projection_ae (L := L)] with x hx
  change _ * J (torusRepresentative4 L (torusProjection4 L x)) = _ * J x
  rw [hx, id_eq]

private theorem torusSmooth_repr_summable (f : PhysicalTorusL2 L) :
    Summable (fun k : Grid 4 => ‖(torusOperatorFourierBasis L).repr f k‖ ^ 2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp ((torusOperatorFourierBasis L).repr f))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Every classically smooth periodic datum gives an admissible spectral `H⁷`
test. Eight coordinate derivatives suffice by Parseval. -/
theorem torusInitialDataSpectralTest_memLp_of_smooth (F : C(PAMTorus L, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 L x))) (im : Bool) :
    MemLp (torusInitialDataSpectralTest (torusInitialDataL2 F) im) 2 (Measure.count : Measure (Grid 4)) := by
  classical
  let f := torusInitialDataL2 F
  let e := torusOperatorFourierBasis L
  let T := torusInitialDataSpectralTest f im
  choose G hG using fun j : Fin 4 => torusSmoothJet_exists_L2 F hF j 8
  let D (k : Grid 4) : ℝ := ‖e.repr f k‖ ^ 2 + ∑ j : Fin 4, ‖e.repr (G j) k‖ ^ 2
  have hFinite (s : Finset (Fin 4)) : Summable (fun k : Grid 4 => ∑ j ∈ s, ‖e.repr (G j) k‖ ^ 2) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : Grid 4 => (0 : ℝ)))
    | insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using (torusSmooth_repr_summable (G j)).add ih
  have hD : Summable D := (torusSmooth_repr_summable f).add (hFinite Finset.univ)
  have hM : Measurable T := measurable_of_countable _
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  apply integrable_count_iff.mpr
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (hD.mul_left (2 * 5^8))
  let B := 1 + torusInitialDataModeSquare L k
  let ξ := periodicFrequency L k
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => ‖ξ i‖) Finset.univ_nonempty
  let r := max 1 ‖ξ j‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hB : 1 ≤ B := le_add_of_nonneg_right (torusInitialDataModeSquare_nonneg L k)
  have hBr : B ≤ 5 * r^2 := by
    have h₁ : 1 ≤ r^2 := by simpa using pow_le_pow_left₀ zero_le_one hr 2
    have h₂ : torusInitialDataModeSquare L k ≤ 4 * r^2 := by
      change ∑ i : Fin 4, ξ i ^ 2 ≤ _
      calc
        _ ≤ ∑ _i : Fin 4, r ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← sq_abs (ξ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hj i hi).trans (le_max_right _ _)) 2
        _ = _ := by simp
    dsimp only [B]
    linarith
  have hComponent (z : ℂ) : ‖torusInitialDataComponent im z‖ ≤ ‖z‖ := by
    rw [torusInitialDataComponent_apply]
    cases im
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have hA : ‖T k‖ ≤ B ^ (4 : ℕ) * ‖e.repr f k‖ := by
    change ‖B ^ ((7 : ℝ) / 2) * torusInitialDataComponent im (e.repr f k)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hB) _), ← Real.rpow_natCast B 4]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB (by norm_num)) (hComponent _)
      (norm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hB) _)
  have hCoeff : ‖e.repr (G j) k‖ = ‖ξ j‖^8 * ‖e.repr f k‖ := by
    dsimp only [e,f,ξ]
    rw [hG j k, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have hR : r^8 * ‖e.repr f k‖ ≤ ‖e.repr f k‖ + ‖e.repr (G j) k‖ := by
    dsimp only [r]
    rcases le_total ‖ξ j‖ 1 with h | h
    · rw [max_eq_left h, one_pow, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [max_eq_right h, ← hCoeff]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hT : ‖T k‖ ≤ 5^4 * (‖e.repr f k‖ + ‖e.repr (G j) k‖) := by
    refine hA.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hB) hBr 4) (norm_nonneg _)).trans ?_)
    rw [mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  rw [← sq_abs (T k)]
  change ‖T k‖^2 ≤ (2 * 5^8) * D k
  refine (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans ?_
  rw [mul_pow, ← pow_mul]
  have hSum : ‖e.repr (G j) k‖^2 ≤ ∑ i : Fin 4, ‖e.repr (G i) k‖^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖e.repr (G i) k‖) (Finset.mem_univ _)
  have hSq : (‖e.repr f k‖ + ‖e.repr (G j) k‖)^2 ≤ 2 * D k := by
    dsimp only [D]
    nlinarith [sq_nonneg (‖e.repr f k‖ - ‖e.repr (G j) k‖)]
  calc
    _ ≤ 5^(4*2) * (2 * D k) := mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = _ := by ring

end PAM4D
