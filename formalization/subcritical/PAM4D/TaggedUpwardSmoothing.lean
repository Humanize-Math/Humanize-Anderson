import PAM4D.TaggedDiagonalPhysical
import PAM4D.TaggedThirdTransport
import PAM4D.TaggedThirdProjectionError
import PAM4D.TaggedAnchoredScalar

/-!
# Exact projection of upward contractions through the relative heat
-/

open Function MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private theorem torusIntegral_cons4 {n : ℕ} (F : (Fin (n+1) → PAMTorus L) → ℝ) (hF : Integrable F) :
    (∫ z, F z) = ∫ a : PAMTorus L, ∫ z : Fin n → PAMTorus L, F (Fin.cons a z) := by
  let e : (PAMTorus L × (Fin n → PAMTorus L)) ≃ᵐ (Fin (n+1) → PAMTorus L) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => PAMTorus L) 0).symm
  have hE (z : PAMTorus L × (Fin n → PAMTorus L)) : e z = Fin.cons z.1 z.2 :=
    Fin.insertNth_zero' z.1 z.2
  have hMP : MeasurePreserving e ((volume : Measure (PAMTorus L)).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PAMTorus L) 0).symm
  have h := (hMP.integrable_comp hF.aestronglyMeasurable).mpr hF
  change Integrable (fun z => F (e z)) ((volume : Measure (PAMTorus L)).prod volume) at h
  calc
    _ = ∫ z, F (e z) ∂((volume : Measure (PAMTorus L)).prod volume) := (hMP.integral_comp' F).symm
    _ = _ := by rw [integral_prod _ h]; simp_rw [hE]

private theorem compactTorusHeat4_shift_mass {t : ℝ} (ht : 0 < t) (a : PAMTorus L) :
    (∫ x, compactTorusHeat4 L t (x-a)) = 1 := by
  simp only [sub_eq_add_neg]
  exact (integral_add_right_eq_self (compactTorusHeat4 L t) (-a)).trans (compactTorusHeat4_mass L ht)

private theorem taggedHeatPairIntegral4 {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (u v : PAMTorus L) :
    (∫ z : PAMTorus L × PAMTorus L, compactTorusHeat4 L θ (z.1-z.2) *
      (compactTorusHeat4 L t (z.1-u) * compactTorusHeat4 L t (z.2-v)) ∂(volume.prod volume)) =
      compactTorusHeat4 L (θ+2*t) (u-v) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := compactComplexConnector_pair_smoothing L ht (θ := (θ : ℂ)) (by simpa using hθ) 1 u v
  rw [show (θ : ℂ) + 2 * (t : ℂ) = ((θ+2*t : ℝ) : ℂ) by push_cast; ring] at h
  simp only [one_mul, compactTorusComplexHeat4_real_time] at h
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans h
  have h₁ : compactTorusHeat4 L t (z.1-u) = compactTorusHeat4 L t (u-z.1) := by
    rw [← neg_sub u z.1, compactTorusHeat4_even L t (u-z.1)]
  have h₂ : compactTorusHeat4 L t (z.2-v) = compactTorusHeat4 L t (v-z.2) := by
    rw [← neg_sub v z.2, compactTorusHeat4_even L t (v-z.2)]
  simp only [Complex.ofReal_mul, h₁, h₂]
  ring

private theorem taggedHeatPairWithExterior4 {n : ℕ} {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ)
    (w : Fin (n+2) → PAMTorus L) :
    (∫ z : Fin (n+2) → PAMTorus L, compactTorusHeat4 L θ (z 0-z 1) *
      ∏ j, compactTorusHeat4 L t (z j-w j)) = compactTorusHeat4 L (θ+2*t) (w 0-w 1) := by
  let X := PAMTorus L
  let K := compactTorusHeat4 L θ
  let p := compactTorusHeat4 L t
  let F (z : Fin (n+2) → X) := K (z 0-z 1) * ∏ j, p (z j-w j)
  have hK : Continuous K := uvCompactTorusHeat4_continuous hθ
  have hp : Continuous p := uvCompactTorusHeat4_continuous ht
  have hF : Continuous F := (hK.comp ((continuous_apply 0).sub (continuous_apply 1))).mul
    (continuous_finset_prod _ fun j _ => hp.comp ((continuous_apply j).sub continuous_const))
  change (∫ z, F z) = _
  rw [torusIntegral_cons4 F (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hSlice (a : X) : (∫ u : Fin (n+1) → X, F (Fin.cons a u)) =
      ∫ b : X, K (a-b) * (p (a-w 0) * p (b-w 1)) := by
    have hC : Continuous (fun u : Fin (n+1) → X => F (Fin.cons a u)) := by
      apply hF.comp
      rw [continuous_pi_iff]
      refine Fin.cases ?_ (fun j => ?_)
      · exact continuous_const
      · exact continuous_apply j
    rw [torusIntegral_cons4 _ (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae
    refine .of_forall fun b => ?_
    simp only [F, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change (∫ z : Fin n → X, K (a-b) * (p (a-w 0) * (p (b-w 1) *
      ∏ j, p (z j - w j.succ.succ)))) = _
    simp_rw [← mul_assoc, integral_const_mul]
    rw [integral_fintype_prod_eq_prod (Fin n) (fun j x => p (x - w j.succ.succ))]
    simp only [p, compactTorusHeat4_shift_mass ht, Finset.prod_const_one, mul_one]
  refine (integral_congr_ae (.of_forall hSlice)).trans ?_
  let G (z : X × X) := K (z.1-z.2) * (p (z.1-w 0) * p (z.2-w 1))
  have hG : Continuous G := (hK.comp (continuous_fst.sub continuous_snd)).mul
    ((hp.comp (continuous_fst.sub continuous_const)).mul (hp.comp (continuous_snd.sub continuous_const)))
  change (∫ a : X, ∫ b : X, G (a,b)) = _
  rw [← integral_prod _ (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact taggedHeatPairIntegral4 ht hθ (w 0) (w 1)

/-- In the relative heat law the difference of the two incident
nonanchor endpoints has heat kernel at twice the smoothing time. All
other endpoint heat factors preserve their own Haar mass. -/
theorem compactDiagonalProfile4_heat_difference01 {n : ℕ} {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ)
    (w : Fin (n+2) → PAMTorus L) :
    (∫ z : Fin (n+2) → PAMTorus L, compactTorusHeat4 L θ (z 0-z 1) *
      compactDiagonalProfile4 L t (z-w)) = compactTorusHeat4 L (θ+2*t) (w 0-w 1) := by
  let X := PAMTorus L
  let Z := Fin (n+2) → X
  let K := compactTorusHeat4 L θ
  let p := compactTorusHeat4 L t
  let F (z : Z × X) := K (z.1 0-z.1 1) * (p z.2 * ∏ j, p (z.1 j-w j-z.2))
  have hp : Continuous p := uvCompactTorusHeat4_continuous ht
  have hK : Continuous K := uvCompactTorusHeat4_continuous hθ
  have hF : Continuous F := (hK.comp (((continuous_apply 0).comp continuous_fst).sub
    ((continuous_apply 1).comp continuous_fst))).mul ((hp.comp continuous_snd).mul
      (continuous_finset_prod _ fun j _ => hp.comp
        ((((continuous_apply j).comp continuous_fst).sub continuous_const).sub continuous_snd)))
  letI : OpensMeasurableSpace Z := inferInstanceAs (OpensMeasurableSpace (Fin (n+2) → PAMTorus L))
  letI : SecondCountableTopology Z := inferInstanceAs (SecondCountableTopology (Fin (n+2) → PAMTorus L))
  have hI : Integrable F ((volume : Measure Z).prod (volume : Measure X)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFib (a : X) : (∫ z : Z, F (z,a)) = p a * compactTorusHeat4 L (θ+2*t) (w 0-w 1) := by
    let b : Z := fun j => w j + a
    have he (z : Z) (j : Fin (n+2)) : z j-w j-a = z j-b j := by dsimp [b]; abel
    change (∫ z : Z, K (z 0-z 1) * (p a * ∏ j, p (z j-w j-a))) = _
    simp_rw [he, mul_left_comm (K _) (p a), integral_const_mul]
    have hb : b 0-b 1 = w 0-w 1 := by dsimp [b]; abel
    rw [taggedHeatPairWithExterior4 ht hθ b, hb]
  change (∫ z : Z, K (z 0-z 1) * compactDiagonalProfile4 L t (z-w)) = _
  simp only [compactDiagonalProfile4, Pi.sub_apply, ← integral_const_mul]
  change (∫ z : Z, ∫ a : X, F (z,a)) = _
  rw [integral_integral_swap hI]
  simp_rw [hFib]
  rw [integral_mul_const, compactTorusHeat4_mass L ht, one_mul]

/-- Moving the two internal endpoint heats back to the upward
connector recovers the raw projected mass of any integrable third
profile, including a profile on a singular reference measure. -/
theorem taggedThirdDefectUpwardMass4_smoothed_exact {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hr : 0 < r) (m : ℂ) (μ : Measure (Fin 5 → PAMTorus L)) [SFinite μ]
    {f : (Fin 5 → PAMTorus L) → ℂ} (hf : Integrable f μ) :
    taggedThirdDefectUpwardMass4 δ r m 0 1 (compactRelativeMeasureSmoothing4 L (δ*r^2) μ f) =
      ∫ w, taggedSingletonHeat4 (r^2) m (w 0 - w 1) * f w ∂μ := by
  let t := δ*r^2
  let θ := (1-2*δ)*r^2
  let Z := Fin 5 → PAMTorus L
  let H (d : PAMTorus L) : ℂ := compactTorusHeat4 L θ d
  let D (z : Z) : ℂ := compactDiagonalProfile4 L t z
  let c : ℂ := (2*r^2 : ℝ) * Complex.exp (-m * (r^2 : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hθ : 0 < θ := by dsimp [θ]; exact mul_pos (by linarith) (by positivity)
  let G (q : Z × Z) := H (q.1 0-q.1 1) * (D (q.1-q.2) * f q.2)
  have hD : Measurable D := Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable L t)
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ)
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := 5) L ht
  obtain ⟨C,hC⟩ := (isCompact_range hH.norm).bddAbove
  have hC' (d : PAMTorus L) : ‖H d‖ ≤ C := hC (Set.mem_range_self d)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  have hF : Integrable (fun z : Z × Z => f z.2) ((volume : Measure Z).prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℂ)).mul_prod hf
  have hG : Integrable G ((volume : Measure Z).prod μ) := by
    refine (hF.norm.const_mul (C*B)).mono' ?_ (.of_forall fun q => ?_)
    · have hHd : Measurable (fun z : Z × Z => H (z.1 0 - z.1 1)) := hH.measurable.comp
        (((measurable_pi_apply 0).comp measurable_fst).sub ((measurable_pi_apply 1).comp measurable_fst))
      exact hHd.aestronglyMeasurable.mul
        ((hD.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    · simp only [G, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hC' _) (hB _) (norm_nonneg _) hC₀) (norm_nonneg _)
  have hPair (w : Z) : (∫ z : Z, H (z 0-z 1) * D (z-w)) =
      (compactTorusHeat4 L (r^2) (w 0-w 1) : ℂ) := by
    have h := compactDiagonalProfile4_heat_difference01 (n := 3) ht hθ w
    rw [show θ+2*t = r^2 by dsimp [θ,t]; ring] at h
    simpa only [H,D, ← Complex.ofReal_mul, integral_complex_ofReal] using congrArg Complex.ofReal h
  unfold taggedThirdDefectUpwardMass4 compactRelativeMeasureSmoothing4
  simp only [smul_eq_mul]
  change (∫ z : Z, c * H (z 0-z 1) * (∫ w, D (z-w) * f w ∂μ)) = _
  simp_rw [mul_assoc, integral_const_mul]
  have hExpand (z : Z) : H (z 0-z 1) * (∫ w, D (z-w) * f w ∂μ) = ∫ w, G (z,w) ∂μ :=
    (integral_const_mul _ _).symm
  simp_rw [hExpand]
  rw [integral_integral_swap hG, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change c * (∫ z : Z, H (z 0-z 1) * (D (z-w) * f w)) = _
  simp_rw [← mul_assoc, integral_mul_const, hPair]
  unfold taggedSingletonHeat4
  dsimp only [c]
  ring

/-- Positivity and the Haar mass of the integrated real heat kernel
give finite mass to each anchored raw leading placement. -/
theorem taggedFreeThirdRaw4_isFiniteMeasure (s : ℝ) (q : Fin 3) (flip : Bool) :
    IsFiniteMeasure (taggedFreeThirdRaw4 (L := L) s q flip) := by
  let K (d : PAMTorus L) : ℝ≥0 := (taggedFreePropagator4 L s d).toNNReal
  let μ : Measure (PAMTorus L) := volume.withDensity fun d => (K d : ℝ≥0∞)
  have hK (d : PAMTorus L) : (K d : ℝ≥0∞) = ‖taggedFreePropagator4 L s d‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (taggedFreePropagator4_real_nonneg L s d)]
    rfl
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.withDensity (fun d => (K d : ℝ≥0∞)) from rfl, withDensity_apply _ .univ,
      setLIntegral_univ]
    simp_rw [hK]
    exact hasFiniteIntegral_iff_enorm.mp (taggedFreePropagator4_integrable L s).hasFiniteIntegral⟩
  change IsFiniteMeasure (μ.map (fun d => taggedThirdRelativePlacement d q flip))
  infer_instance

/-- Summing the softened upward contractions of the two smoothed raw
placements recovers the exact massive I/J coefficient used by the
projected two-tag scalar split. -/
theorem taggedThirdDefectUpwardMass4_free_placements {δ r : ℝ} (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hr : 0 < r) (m : ℂ) (q : Fin 3) :
    taggedThirdDefectUpwardMass4 δ r m 0 1
      (compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRaw4 (r^2) q false) (fun _ => 1)) +
      taggedThirdDefectUpwardMass4 δ r m 0 1
        (compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRaw4 (r^2) q true) (fun _ => 1)) =
      taggedThirdMassiveAnchoredMass4 (L := L) (r^2) m q := by
  have h (flip : Bool) : taggedThirdDefectUpwardMass4 δ r m 0 1
      (compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRaw4 (r^2) q flip) (fun _ => 1)) =
      ∫ w, taggedSingletonHeat4 (r^2) m (w 0 - w 1) ∂taggedFreeThirdRaw4 (L := L) (r^2) q flip := by
    letI := taggedFreeThirdRaw4_isFiniteMeasure (L := L) (r^2) q flip
    simpa only [mul_one] using taggedThirdDefectUpwardMass4_smoothed_exact hδ hδh hr m
      (taggedFreeThirdRaw4 (r^2) q flip) (integrable_const (1 : ℂ))
  rw [h false, h true]
  rfl

end PAM4D
