import PAM4D.NoiseSampleMoments
import PAM4D.NoisePhysicalScaling
import Mathlib.Analysis.Convex.Integral

/-! The numerical parametrix noise bound from a fourth moment on each
physical cell and a finite covering of the torus. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal ContinuousMap Interval Topology

noncomputable section

namespace PAM4D

private def cellTailMajorant (t : ℝ) : ℝ :=
  (1026 + Real.exp 1) * Real.exp (-t) * (4 * t ^ 3)

private theorem cellTailMajorant_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cellTailMajorant t := by
  dsimp [cellTailMajorant]
  positivity

private theorem cellTailMajorant_integrable : IntegrableOn cellTailMajorant (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (3 : ℝ))
    (b := 1) (by norm_num) le_rfl (by norm_num)
  have hEq (t : ℝ) :
      ((1026 + Real.exp 1) * 4) * (t ^ (3 : ℝ) * Real.exp (-(1 : ℝ) * t ^ (1 : ℝ))) =
        cellTailMajorant t := by
    rw [show t ^ (3 : ℝ) = t ^ (3 : ℕ) from Real.rpow_natCast t 3, Real.rpow_one, neg_one_mul]
    unfold cellTailMajorant
    ring
  simpa only [hEq] using h.const_mul ((1026 + Real.exp 1) * 4)

private def cellFourthConstant : ℝ := 1 + ∫ t in Ioi (0 : ℝ), cellTailMajorant t

private theorem cellFourthConstant_pos : 0 < cellFourthConstant :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (setIntegral_nonneg measurableSet_Ioi (fun _ ht => cellTailMajorant_nonneg ht.le))

private theorem unitGaussianTail_fourth_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    (hTail : ∀ r ≥ 1, P {ω | r < X ω} ≤ ENNReal.ofReal (1026 * Real.exp (-(r ^ 2)))) :
    Integrable (fun ω => X ω ^ 4) P ∧ (∫ ω, X ω ^ 4 ∂P) ≤ cellFourthConstant := by
  let g (t : ℝ) := 4 * t ^ 3
  have hg : Continuous g := continuous_const.mul (continuous_id.pow 3)
  have hgn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by dsimp [g]; positivity
  have hgI (t : ℝ) : (∫ v in (0 : ℝ)..t, g v) = t ^ 4 := by
    simp only [g, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by decide : (4 : ℕ) ≠ 0), sub_zero]
    ring
  have hi := integrable_pow_of_gaussian_tail hX hX₀ (K := 1) (C := 1026) zero_lt_one (by norm_num)
    (fun r hr => by simpa only [div_one] using hTail r hr) 4
  refine ⟨hi, ?_⟩
  have hTail' (t : ℝ) (ht : 0 < t) :
      P {ω | t < X ω} ≤ ENNReal.ofReal ((1026 + Real.exp 1) * Real.exp (-t)) := by
    by_cases h : 1 ≤ t
    · refine (hTail t h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)))
      · exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr h)]
    · calc
        _ ≤ 1 := by rw [← measure_univ (μ := P)]; exact measure_mono (subset_univ _)
        _ = ENNReal.ofReal (Real.exp 0) := by rw [Real.exp_zero, ENNReal.ofReal_one]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.exp_zero]
          calc
            _ ≤ Real.exp (1 + -t) := Real.one_le_exp_iff.mpr (by linarith)
            _ = Real.exp 1 * Real.exp (-t) := Real.exp_add _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have hLe : ENNReal.ofReal (∫ ω, X ω ^ 4 ∂P) ≤ ENNReal.ofReal (∫ t in Ioi (0 : ℝ), cellTailMajorant t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => pow_nonneg (hX₀ _) _),
      ofReal_integral_eq_lintegral_ofReal cellTailMajorant_integrable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ ht => cellTailMajorant_nonneg ht.le))]
    simp_rw [← hgI]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul P (.of_forall hX₀) hX.aemeasurable
      (fun t _ => hg.intervalIntegrable 0 t)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => hgn t ht.le))]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    change P {ω | t < X ω} * ENNReal.ofReal (g t) ≤ ENNReal.ofReal (cellTailMajorant t)
    change P {ω | t < X ω} * ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (((1026 + Real.exp 1) * Real.exp (-t)) * g t)
    rw [ENNReal.ofReal_mul (show 0 ≤ (1026 + Real.exp 1) * Real.exp (-t) by positivity)]
    exact mul_le_mul_right' (hTail' t ht) _
  exact ((ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioi
    (fun _ ht => cellTailMajorant_nonneg ht.le))).mp hLe).trans (le_add_of_nonneg_left zero_le_one)

private def noiseCellNorm {L : ℝ} [Fact (0 < L)] (x : Coordinates 4) (d : ℝ)
    (f : C(PAMTorus L, ℂ)) : ℝ :=
  ⨆ z : noiseCell4 x d, ‖f (torusProjection4 L z.1)‖

private theorem noiseCellNorm_bddAbove {L : ℝ} [Fact (0 < L)] (x : Coordinates 4) (d : ℝ)
    (f : C(PAMTorus L, ℂ)) :
    BddAbove (range fun z : noiseCell4 x d => ‖f (torusProjection4 L z.1)‖) :=
  ⟨‖f‖, by rintro _ ⟨z, rfl⟩; exact f.norm_coe_le_norm _⟩

private theorem noiseCellNorm_ge {L : ℝ} [Fact (0 < L)] (x : Coordinates 4) (d : ℝ)
    (f : C(PAMTorus L, ℂ)) {z : Coordinates 4} (hz : z ∈ noiseCell4 x d) :
    ‖f (torusProjection4 L z)‖ ≤ noiseCellNorm x d f :=
  le_ciSup (noiseCellNorm_bddAbove x d f) (⟨z, hz⟩ : noiseCell4 x d)

private theorem noiseCell_anchor {x : Coordinates 4} {d : ℝ} (hd : 0 < d) :
    x ∈ noiseCell4 x d := mem_pi.mpr fun _ _ => ⟨le_rfl, lt_add_of_pos_right _ hd⟩

private theorem noiseCellNorm_nonneg {L : ℝ} [Fact (0 < L)] (x : Coordinates 4) {d : ℝ} (hd : 0 < d)
    (f : C(PAMTorus L, ℂ)) : 0 ≤ noiseCellNorm x d f :=
  (norm_nonneg _).trans (noiseCellNorm_ge x d f (noiseCell_anchor hd))

private theorem noiseCellNorm_measurable {L : ℝ} [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ x, Measurable (fun ω => A ω x))
    (x : Coordinates 4) {d : ℝ} (hd : 0 < d) :
    Measurable (fun ω => noiseCellNorm x d (A ω)) := by
  letI : Nonempty (noiseCell4 x d) := ⟨⟨x, noiseCell_anchor hd⟩⟩
  obtain ⟨q, hq⟩ := exists_dense_seq (noiseCell4 x d)
  have hProj : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hEq (ω : Ω) : noiseCellNorm x d (A ω) = ⨆ n, ‖A ω (torusProjection4 L (q n).1)‖ := by
    have hB : BddAbove (range fun n => ‖A ω (torusProjection4 L (q n).1)‖) :=
      ⟨‖A ω‖, by rintro _ ⟨n, rfl⟩; exact (A ω).norm_coe_le_norm _⟩
    have hClosed : IsClosed {z : noiseCell4 x d |
        ‖A ω (torusProjection4 L z.1)‖ ≤ ⨆ n, ‖A ω (torusProjection4 L (q n).1)‖} :=
      isClosed_le (((A ω).continuous.comp (hProj.comp continuous_subtype_val)).norm) continuous_const
    have hSub : range q ⊆ {z : noiseCell4 x d |
        ‖A ω (torusProjection4 L z.1)‖ ≤ ⨆ n, ‖A ω (torusProjection4 L (q n).1)‖} := by
      rintro _ ⟨n, rfl⟩
      exact le_ciSup hB n
    exact le_antisymm (ciSup_le fun z => closure_minimal hSub hClosed (hq z))
      (ciSup_le fun n => noiseCellNorm_ge x d _ (q n).2)
  simp_rw [hEq]
  exact Measurable.iSup fun n => (hA _).norm

/-- The spatial noise sample viewed in the sup norm on the compact torus. -/
def torusNoiseSupSample {L : ℝ} [Fact (0 < L)] {Ω : Type*} (ξ : PAMTorus L → Ω → ℝ)
    (hξ : ∀ ω, Continuous (fun z => ξ z ω)) (ω : Ω) : C(PAMTorus L, ℂ) :=
  ⟨fun z => (ξ z ω : ℂ), Complex.continuous_ofReal.comp (hξ ω)⟩

private theorem noiseCell_fourth_moment {L : ℝ} [Fact (0 < L)] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ z, Measurable (fun ω => A ω z))
    (x : Coordinates 4) {d M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hTail : ∀ u ≥ 1, P {ω | ∃ z ∈ noiseCell4 x d, M * u < ‖A ω (torusProjection4 L z)‖} ≤
      ENNReal.ofReal (1026 * Real.exp (-(u ^ 2)))) :
    Integrable (fun ω => noiseCellNorm x d (A ω) ^ 4) P ∧
      (∫ ω, noiseCellNorm x d (A ω) ^ 4 ∂P) ≤ cellFourthConstant * M ^ 4 := by
  let Z (ω : Ω) := noiseCellNorm x d (A ω)
  let X (ω : Ω) := Z ω / M
  have hZ : Measurable Z := noiseCellNorm_measurable A hA x hd
  have hZ₀ (ω : Ω) : 0 ≤ Z ω := noiseCellNorm_nonneg x hd _
  have hX : Measurable X := hZ.div_const _
  have hX₀ (ω : Ω) : 0 ≤ X ω := div_nonneg (hZ₀ ω) hM.le
  have hXtail (u : ℝ) (hu : 1 ≤ u) : P {ω | u < X ω} ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) := by
    letI : Nonempty (noiseCell4 x d) := ⟨⟨x, noiseCell_anchor hd⟩⟩
    refine (measure_mono (fun ω hω => ?_)).trans (hTail u hu)
    have h : u * M < Z ω := (lt_div_iff₀ hM).mp hω
    obtain ⟨z, hz⟩ := (lt_ciSup_iff (noiseCellNorm_bddAbove x d (A ω))).mp h
    exact ⟨z.1, z.2, by simpa only [mul_comm M u] using hz⟩
  have hEq (ω : Ω) : Z ω ^ 4 = M ^ 4 * X ω ^ 4 := by
    rw [show Z ω = M * X ω by dsimp [X]; field_simp [hM.ne'], mul_pow]
  obtain ⟨hi, hBound⟩ := unitGaussianTail_fourth_bound hX hX₀ hXtail
  change Integrable (fun ω => Z ω ^ 4) P ∧ (∫ ω, Z ω ^ 4 ∂P) ≤ cellFourthConstant * M ^ 4
  simp_rw [hEq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm cellFourthConstant]
  exact mul_le_mul_of_nonneg_left hBound (by positivity)

private theorem torus_cell_count {L d : ℝ} (hd : 0 < d) (hdL : d ≤ L) :
    (Fintype.card (Fin 4 → Fin ⌈L / d⌉₊) : ℝ) ≤ (2 * (L / d)) ^ 4 := by
  have hr : 1 ≤ L / d := (le_div_iff₀ hd).mpr (by simpa using hdL)
  have hceil : (⌈L / d⌉₊ : ℝ) ≤ 2 * (L / d) := by
    linarith [Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans hr)]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hceil 4

/-- Quantitative sup norm estimate obtained by summing fourth moments
over the finite cover. The cell scale can depend on the mollifier or
cutoff. No independence of the fields on different cells is required. -/
private theorem torus_sample_L2_of_cell_tails {L : ℝ} [hL : Fact (0 < L)] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ z, Measurable (fun ω => A ω z))
    {d M : ℝ} (hd : 0 < d) (hdL : d ≤ L) (hM : 0 < M)
    (hTail : ∀ x u, 1 ≤ u →
      P {ω | ∃ z ∈ noiseCell4 x d, M * u < ‖A ω (torusProjection4 L z)‖} ≤
        ENNReal.ofReal (1026 * Real.exp (-(u ^ 2)))) :
    MemLp A 2 P ∧ Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂P) ≤
      Real.sqrt (Real.sqrt cellFourthConstant) * M * (2 * (L / d)) := by
  let J := Fin 4 → Fin ⌈L / d⌉₊
  let Z (k : J) (ω : Ω) := noiseCellNorm (fun i => d * (k i : ℕ)) d (A ω)
  let S (ω : Ω) := ∑ k : J, Z k ω ^ 4
  let Q := Real.sqrt (Real.sqrt cellFourthConstant)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQpow : Q ^ 4 = cellFourthConstant := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      show Q ^ 2 = Real.sqrt cellFourthConstant from Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt cellFourthConstant_pos.le]
  have hi (k : J) : Integrable (fun ω => Z k ω ^ 4) P ∧
      (∫ ω, Z k ω ^ 4 ∂P) ≤ cellFourthConstant * M ^ 4 :=
    noiseCell_fourth_moment A hA _ hd hM (hTail _)
  have hS (ω : Ω) : 0 ≤ S ω := Finset.sum_nonneg fun _ _ => pow_nonneg (noiseCellNorm_nonneg _ hd _) _
  have hdom (ω : Ω) : ‖A ω‖ ^ 4 ≤ S ω := by
    let V := Real.sqrt (Real.sqrt (S ω))
    have hV : 0 ≤ V := Real.sqrt_nonneg _
    have hVfour : V ^ 4 = S ω := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        show V ^ 2 = Real.sqrt (S ω) from Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (hS ω)]
    have hN : ‖A ω‖ ≤ V := by
      apply (ContinuousMap.norm_le _ hV).mpr
      intro z
      have hR : torusRepresentative4 L z ∈ periodCell L := by
        rw [periodCell_eq_pi hL.out]
        exact mem_pi.mpr fun j _ => by
          simpa only [torusRepresentative4, zero_add] using (AddCircle.measurableEquivIco L 0 (z j)).2
      obtain ⟨k, hk⟩ := exists_mem_noiseCell4_period hd hL.out (torusRepresentative4 L z) hR
      have hkZ : ‖A ω z‖ ≤ Z k ω := by
        simpa only [torusProjection4_representative] using noiseCellNorm_ge _ d (A ω) hk
      have hZle : Z k ω ^ 4 ≤ V ^ 4 := hVfour ▸ Finset.single_le_sum (f := fun j : J => Z j ω ^ 4)
        (fun _ _ => pow_nonneg (noiseCellNorm_nonneg _ hd _) _) (Finset.mem_univ k)
      exact hkZ.trans ((pow_le_pow_iff_left₀ (noiseCellNorm_nonneg _ hd _) hV (by norm_num : (4 : ℕ) ≠ 0)).mp hZle)
    rw [← hVfour]
    exact pow_le_pow_left₀ (norm_nonneg _) hN 4
  have hSi : Integrable S P := integrable_finset_sum _ (fun k _ => (hi k).1)
  have hMeas := continuousSample_norm_measurable A hA
  have hi4 : Integrable (fun ω => ‖A ω‖ ^ 4) P := by
    refine hSi.mono' (hMeas.pow_const 4).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom ω
  have hi2 : Integrable (fun ω => ‖A ω‖ ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hi4).mono' (hMeas.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖A ω‖ ^ 2 ≤ 1 + ‖A ω‖ ^ 4
    nlinarith only [sq_nonneg (‖A ω‖ ^ 2 - 1)]
  have h4 : (∫ ω, ‖A ω‖ ^ 4 ∂P) ≤ (Q * M * (2 * (L / d))) ^ 4 := by
    calc
      _ ≤ ∫ ω, S ω ∂P := integral_mono hi4 hSi hdom
      _ = ∑ k : J, ∫ ω, Z k ω ^ 4 ∂P := integral_finset_sum _ (fun k _ => (hi k).1)
      _ ≤ ∑ _k : J, cellFourthConstant * M ^ 4 := Finset.sum_le_sum (fun k _ => (hi k).2)
      _ = (Fintype.card J : ℝ) * (cellFourthConstant * M ^ 4) := by simp
      _ ≤ (2 * (L / d)) ^ 4 * (cellFourthConstant * M ^ 4) :=
        mul_le_mul_of_nonneg_right (torus_cell_count hd hdL)
          (mul_nonneg cellFourthConstant_pos.le (pow_nonneg hM.le _))
      _ = _ := by simp only [mul_pow, hQpow]; ring
  have hJensen : (∫ ω, ‖A ω‖ ^ 2 ∂P) ^ 2 ≤ ∫ ω, ‖A ω‖ ^ 4 ∂P := by
    have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (continuous_id.pow 2).continuousOn
      isClosed_Ici (f := fun ω => ‖A ω‖ ^ 2) (.of_forall fun _ => mem_Ici.mpr (sq_nonneg _)) hi2
      (by simpa only [Function.comp_def, ← pow_mul] using hi4)
    simpa only [← pow_mul] using hj
  have hLp : MemLp A 2 P :=
    (memLp_two_iff_integrable_sq_norm (continuousSample_stronglyMeasurable A hA).aestronglyMeasurable).mpr hi2
  have hQM : 0 ≤ Q * M * (2 * (L / d)) :=
    mul_nonneg (mul_nonneg hQ hM.le) (mul_nonneg (by norm_num) (div_nonneg hL.out.le hd.le))
  refine ⟨hLp, (Real.sqrt_le_iff).mpr ⟨hQM, ?_⟩⟩
  exact (sq_le_sq₀ (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)).mp
    ((hJensen.trans h4).trans_eq (by ring))

/-- The constant in the uniform physical mollifier sup norm bound. -/
def physicalPeriodicNoiseL2Constant (R B K : ℝ) : ℝ :=
  132 * Real.sqrt (Real.sqrt cellFourthConstant) * physicalNoiseScale R B K

theorem physicalPeriodicNoiseL2Constant_pos {R B K : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 < physicalPeriodicNoiseL2Constant R B K := by
  have hQ : 0 < Real.sqrt (Real.sqrt cellFourthConstant) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr cellFourthConstant_pos)
  unfold physicalPeriodicNoiseL2Constant
  exact mul_pos (mul_pos (by norm_num) hQ) (physicalNoiseScale_pos hR hB hK)

theorem physicalPeriodicNoise_cutoff_eventually {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧ ε * (2 * (R + 3)) < 1 := by
  have hr : 0 < 2 * (R + 3) := by positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (2 * (R + 3))⁻¹ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hr))
  have hsmall' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hsmall, hsmall'] with ε hε hεr hε₁
  exact ⟨hε, hε₁.le, (lt_div_iff₀ hr).mp (by rwa [one_div])⟩

/-- Convert between the square-root moment and the (L^2) seminorm
of a continuous sample. -/
theorem torusNoiseSupSample_eLpNorm_eq {L : ℝ} [Fact (0 < L)] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → C(PAMTorus L, ℂ)} (hA : MemLp A 2 P) :
    eLpNorm A 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂P)) := by
  rw [hA.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    show ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) by intro x; exact Real.rpow_natCast x 2,
    Real.sqrt_eq_rpow]

theorem torusNoiseSupSample_secondMoment_le {L : ℝ} [Fact (0 < L)] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → C(PAMTorus L, ℂ)} {b : ℝ}
    (h : Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂P) ≤ b) :
    (∫ ω, ‖A ω‖ ^ 2 ∂P) ≤ b ^ 2 :=
  ((Real.sqrt_le_iff).mp h).2

/-- The physical mollified field satisfies the manuscript's numerical
parametrix bound. The small-cutoff threshold depends only on the support
radius, and the bound is uniform over periods (L ≥ 1). -/
theorem physicalPeriodicNoise_L2_sup_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L ε R B K : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hClear : ε * (2 * (R + 3)) < 1)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : PAMTorus L → Ω → ℝ) (hξm : ∀ z, Measurable (ξ z))
    (hξc : ∀ ω, Continuous (fun z => ξ z ω))
    (hξ : let hm := realMollifierDilation4_measurable ε hφ
      let hs := realMollifierDilation4_support hε hSupport
      let hb := realMollifierDilation4_abs_bound hε hB
      let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
      ∀ z, ξ z =ᵐ[P] W.evaluate (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
        (torusRealMollifier_abs_le hL hr hs hb) z)) :
    MemLp (torusNoiseSupSample ξ hξc) 2 P ∧
      Real.sqrt (∫ ω, ‖torusNoiseSupSample ξ hξc ω‖ ^ 2 ∂P) ≤
        physicalPeriodicNoiseL2Constant R B K * L / ε ^ 3 := by
  let A := torusNoiseSupSample ξ hξc
  let S := physicalNoiseScale R B K / ε ^ 2
  have hS : 0 < S := div_pos (physicalNoiseScale_pos hR hB₀ hK₀) (sq_pos_of_pos hε)
  have hA (z : PAMTorus L) : Measurable (fun ω => A ω z) :=
    Complex.continuous_ofReal.measurable.comp (hξm z)
  let lift (z : Coordinates 4) := ξ (torusProjection4 L z)
  have hProj : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hClear' : 3 * ε + ε * R < L / 2 := by nlinarith only [hClear, hL]
  obtain ⟨hNorm, hDiff⟩ := physicalPeriodicNoiseTest_bounds hL hε hR hB₀ hK₀ hClear' hφ hSupport hB hK
  have hTail (x : Coordinates 4) (u : ℝ) (hu : 1 ≤ u) :
      P {ω | ∃ z ∈ noiseCell4 x ε, (66 * S) * u < ‖A ω (torusProjection4 L z)‖} ≤
        ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) := by
    simpa only [A, torusNoiseSupSample, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, lift] using
      W.noiseCell4_abs_gaussian_tail _ lift (fun z => hξ (torusProjection4 L z))
        (fun ω => (hξc ω).comp hProj) hε hS hu hNorm (fun z w hzw => hDiff z w hzw.le) x
  have h := torus_sample_L2_of_cell_tails A hA hε (hε₁.trans hL) (M := 66 * S) (by positivity) hTail
  refine ⟨h.1, h.2.trans_eq ?_⟩
  dsimp only [S, physicalPeriodicNoiseL2Constant]
  field_simp [hε.ne']
  ring

end PAM4D
