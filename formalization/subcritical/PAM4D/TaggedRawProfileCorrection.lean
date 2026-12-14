import PAM4D.TaggedRawProfileDerivative

/-!
# Quantitative correction from the differentiated raw third profile
-/

open Filter MeasureTheory

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Weighted mass of the actual anchored measure after the external
heat smoothing on the six endpoints. -/
def taggedThirdRawMoment4 (r : ℝ) (P : ℕ) (s : ℝ) (μ : Measure (Fin 5 → PAMTorus L)) : ℝ :=
  ∫ z : Fin 5 → PAMTorus L, uvScaledExteriorWeight r P z *
    ∫ p, compactDiagonalProfile4 L s (z - p) ∂μ

theorem taggedThirdRawMoment4_nonneg {r : ℝ} (hr : 0 < r) (P : ℕ) (s : ℝ)
    (μ : Measure (Fin 5 → PAMTorus L)) : 0 ≤ taggedThirdRawMoment4 r P s μ :=
  integral_nonneg fun z => mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z))
    (integral_nonneg fun _ => compactDiagonalProfile4_nonneg L s _)

theorem taggedFreeThirdRawMoments4_bound (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 0 < r → ∀ (q : Fin 3) (flip : Bool),
      taggedThirdRawMoment4 r P (δ * r ^ 2) (taggedFreeThirdRaw4 (L := L) (r ^ 2) q flip) +
        taggedThirdRawMoment4 r P (δ * r ^ 2) (taggedFreeThirdRawDerivative4 (L := L) (r ^ 2) q flip) ≤
      C * r ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := taggedThirdSmoothedProfile_weighted P hδ
  refine ⟨C, hC, ?_⟩
  intro L r hL hr q flip
  have hK := (taggedFreePropagator4_measurable L (r ^ 2)).real_toNNReal
  have hH : Measurable (taggedFreeThirdHeatDensity4 (L := L) (r ^ 2)) :=
    ((compactTorusHeat4_measurable L (r ^ 2)).const_mul _).real_toNNReal
  unfold taggedThirdRawMoment4 taggedFreeThirdRaw4 taggedFreeThirdRawDerivative4
  simp_rw [taggedThirdAnchoredRawMeasure4_smooth _ hK,
    taggedThirdAnchoredRawMeasure4_smooth _ hH, Real.coe_toNNReal _ (taggedFreePropagator4_real_nonneg L _ _),
    taggedFreeThirdHeatDensity4_coe (sq_nonneg r)]
  exact hBound hr q flip

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]

local instance (priority := 1001) taggedRawProfileCorrectionNormedSpace : NormedSpace ℝ A :=
  (‹NormedAlgebra ℝ A›).toNormedSpace

/-- Physical arity-three spatial norm of a single signed coefficient
times one anchored placement. -/
def taggedThirdProfileNorm4 (r : ℝ) (P : ℕ) (s : ℝ) (μ : Measure (Fin 5 → PAMTorus L)) (a : A) : ℝ :=
  (r ^ 2)⁻¹ * ∫ z : Fin 5 → PAMTorus L, uvScaledExteriorWeight r P z *
    ‖(∫ p, compactDiagonalProfile4 L s (z - p) ∂μ) • a‖

omit [NormedAlgebra ℂ A] in
theorem taggedThirdProfileNorm4_eq (r : ℝ) (P : ℕ) (s : ℝ)
    (μ : Measure (Fin 5 → PAMTorus L)) (a : A) :
    taggedThirdProfileNorm4 r P s μ a = ((r ^ 2)⁻¹ * taggedThirdRawMoment4 r P s μ) * ‖a‖ := by
  unfold taggedThirdProfileNorm4 taggedThirdRawMoment4
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ ∫ p, compactDiagonalProfile4 L s (z - p) ∂μ from
    integral_nonneg fun _ => compactDiagonalProfile4_nonneg L s _), mul_assoc]

theorem taggedThirdRawMoment4_normalize {r C M : ℝ} (hr : 0 < r) (hM : M ≤ C * r ^ 2) :
    (r ^ 2)⁻¹ * M ≤ C := by
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_
  field_simp

/-- The two correction terms from differentiating and subtracting one
physical third-profile placement have the rate used in the tagged source.
The massive multiplier is allowed to be different at each central slot. -/
theorem taggedThirdRawProfileCorrection4_bound (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r h B R : ℝ} [Fact (0 < L)], 0 < r → 0 ≤ h → 0 ≤ B → 0 ≤ R →
      ∀ (q : Fin 3) (flip : Bool) (m : ℂ), 0 ≤ m.re → ‖m‖ ≤ B →
      ∀ (a b da db : A), ‖a‖ ≤ R * h → ‖b‖ ≤ R * h → ‖da‖ ≤ R * h ^ 2 → ‖db‖ ≤ R * h ^ 2 →
        taggedThirdProfileNorm4 r P (δ * r ^ 2) (taggedFreeThirdRaw4 (L := L) (r ^ 2) q flip)
          (da * b + a * db) +
        taggedThirdProfileNorm4 r P (δ * r ^ 2) (taggedFreeThirdRawDerivative4 (L := L) (r ^ 2) q flip)
          ((Complex.exp (-m * (r ^ 2 : ℝ)) - 1) • (a * b)) ≤
        C * R ^ 2 * h ^ 2 * (h + min 2 (B * r ^ 2)) := by
  obtain ⟨C,hC,hBound⟩ := taggedFreeThirdRawMoments4_bound P hδ
  refine ⟨2 * C, by positivity, ?_⟩
  intro L r h B R hL hr hh hB hR q flip m hm hmB a b da db ha hb hda hdb
  let μ : Measure (Fin 5 → PAMTorus L) := taggedFreeThirdRaw4 (r ^ 2) q flip
  let ν : Measure (Fin 5 → PAMTorus L) := taggedFreeThirdRawDerivative4 (r ^ 2) q flip
  let s := δ * r ^ 2
  let w := min 2 (B * r ^ 2)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hMass : taggedThirdRawMoment4 r P s μ + taggedThirdRawMoment4 r P s ν ≤ C * r ^ 2 :=
    hBound hr q flip
  have hμ₀ := taggedThirdRawMoment4_nonneg hr P s μ
  have hν₀ := taggedThirdRawMoment4_nonneg hr P s ν
  have hμ := taggedThirdRawMoment4_normalize hr ((le_add_of_nonneg_right hν₀).trans hMass)
  have hν := taggedThirdRawMoment4_normalize hr ((le_add_of_nonneg_left hμ₀).trans hMass)
  have hD : ‖da * b + a * db‖ ≤ 2 * R ^ 2 * h ^ 3 := by
    calc
      _ ≤ ‖da * b‖ + ‖a * db‖ := norm_add_le _ _
      _ ≤ (R * h ^ 2) * (R * h) + (R * h) * (R * h ^ 2) :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_mul hda hb (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul ha hdb (norm_nonneg _) (by positivity)))
      _ = _ := by ring
  have hP : ‖(Complex.exp (-m * (r ^ 2 : ℝ)) - 1) • (a * b)‖ ≤ w * (R ^ 2 * h ^ 2) := by
    rw [norm_smul]
    apply mul_le_mul _ _ (norm_nonneg _) hw
    · exact (heatMass_perturbation hm (sq_nonneg r)).trans
        (min_le_min_left _ (mul_le_mul_of_nonneg_right hmB (sq_nonneg r)))
    · exact (norm_mul_le _ _).trans ((mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq (by ring))
  change taggedThirdProfileNorm4 r P s μ _ + taggedThirdProfileNorm4 r P s ν _ ≤ _
  rw [taggedThirdProfileNorm4_eq, taggedThirdProfileNorm4_eq]
  calc
    _ ≤ C * (2 * R ^ 2 * h ^ 3) + C * (w * (R ^ 2 * h ^ 2)) :=
      add_le_add (mul_le_mul hμ hD (norm_nonneg _) hC) (mul_le_mul hν hP (norm_nonneg _) hC)
    _ ≤ 2 * C * R ^ 2 * h ^ 2 * (h + w) := by
      linarith only [show 0 ≤ C * w * R ^ 2 * h ^ 2 by positivity]

end PAM4D
