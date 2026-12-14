import PAM4D.Noise

/-! Coupling the Euclidean and periodic tests by restriction to a centered
fundamental cell, with the Haar normalization fixed by its projection. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def centeredFundamentalCell4 (L : ℝ) : Set (Coordinates 4) :=
  Set.pi Set.univ (fun _ => Ico (-L / 2) (L / 2))

theorem centeredFundamentalCell4_measurable (L : ℝ) : MeasurableSet (centeredFundamentalCell4 L) :=
  MeasurableSet.pi finite_univ.countable (fun _ _ => measurableSet_Ico)

theorem torusProjection4_centered_measurePreserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (torusProjection4 L) (volume.restrict (centeredFundamentalCell4 L)) volume := by
  have h₁ : ∀ i : Fin 4, MeasurePreserving (fun x : ℝ => (x : AddCircle L))
      (volume.restrict (Ico (-L / 2) (L / 2))) volume := by
    intro _
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [show (-L / 2 : ℝ) + L = L / 2 by ring] using AddCircle.measurePreserving_mk L (-L / 2)
  have hπ := measurePreserving_pi (fun _ : Fin 4 => volume.restrict (Ico (-L / 2) (L / 2)))
    (fun _ : Fin 4 => (volume : Measure (AddCircle L))) h₁
  rw [centeredFundamentalCell4, volume_pi, Measure.restrict_pi_pi]
  exact hπ

private def extendRestrictedL2Value {X : Type*} [MeasurableSpace X] (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) (f : Lp ℝ 2 (μ.restrict S)) : Lp ℝ 2 μ :=
  ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp f)).toLp (S.indicator f)

private theorem extendRestrictedL2Value_coe {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) (f : Lp ℝ 2 (μ.restrict S)) :
    ⇑(extendRestrictedL2Value μ hS f) =ᵐ[μ] S.indicator f := MemLp.coeFn_toLp _

/-- Extension by zero of a square-integrable function on a measurable set. -/
def extendRestrictedL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) : Lp ℝ 2 (μ.restrict S) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := extendRestrictedL2Value μ hS
  map_add' f g := by
    apply Lp.ext
    refine (extendRestrictedL2Value_coe μ hS (f + g)).trans ?_
    have h := (ae_eq_restrict_iff_indicator_ae_eq hS).mp (Lp.coeFn_add f g)
    refine h.trans ?_
    filter_upwards [Lp.coeFn_add (extendRestrictedL2Value μ hS f) (extendRestrictedL2Value μ hS g),
      extendRestrictedL2Value_coe μ hS f, extendRestrictedL2Value_coe μ hS g] with x hAdd hf hg
    rw [hAdd]
    by_cases hx : x ∈ S <;> simp [hx, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    refine (extendRestrictedL2Value_coe μ hS (c • f)).trans ?_
    have h := (ae_eq_restrict_iff_indicator_ae_eq hS).mp (Lp.coeFn_smul c f)
    refine h.trans ?_
    filter_upwards [Lp.coeFn_smul c (extendRestrictedL2Value μ hS f), extendRestrictedL2Value_coe μ hS f] with x hsm hf
    simp only [RingHom.id_apply]
    rw [hsm]
    by_cases hx : x ∈ S <;> simp [hx, hf]
  norm_map' f := by
    change ‖extendRestrictedL2Value μ hS f‖ = ‖f‖
    rw [extendRestrictedL2Value, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hS, ← Lp.norm_def]

theorem extendRestrictedL2_coe {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) (f : Lp ℝ 2 (μ.restrict S)) :
    ⇑(extendRestrictedL2 μ hS f) =ᵐ[μ] S.indicator f := extendRestrictedL2Value_coe μ hS f

/-- Pull back a Haar-torus test to the centered fundamental cell and extend
it by zero to the whole Euclidean space. -/
def centeredTorusL2Embedding (L : ℝ) [Fact (0 < L)] :
    Lp ℝ 2 (volume : Measure (PAMTorus L)) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (Coordinates 4)) :=
  (extendRestrictedL2 volume (centeredFundamentalCell4_measurable L)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (torusProjection4 L) (torusProjection4_centered_measurePreserving L))

theorem centeredTorusL2Embedding_coe (L : ℝ) [Fact (0 < L)]
    (f : Lp ℝ 2 (volume : Measure (PAMTorus L))) :
    ⇑(centeredTorusL2Embedding L f) =ᵐ[volume] (centeredFundamentalCell4 L).indicator (f ∘ torusProjection4 L) := by
  let F := Lp.compMeasurePreserving (torusProjection4 L) (torusProjection4_centered_measurePreserving L) f
  have h := Lp.coeFn_compMeasurePreserving f (torusProjection4_centered_measurePreserving L)
  exact (extendRestrictedL2_coe volume (centeredFundamentalCell4_measurable L) F).trans
    ((ae_eq_restrict_iff_indicator_ae_eq (centeredFundamentalCell4_measurable L)).mp h)

/-- Pulling a white-noise law back through an `L²` linear isometry preserves
the finite Gaussian law and its Gram covariance. -/
def WhiteNoiseLaw.comapIsometry {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure X} {ν : Measure Y} {P : Measure Ω} (W : WhiteNoiseLaw ν P)
    (J : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν) : WhiteNoiseLaw μ P where
  evaluate := fun f => W.evaluate (J f)
  measurable_evaluate := fun f => W.measurable_evaluate (J f)
  finiteLaw f := by
    obtain ⟨d, a, hLaw, hCov⟩ := W.finiteLaw (fun i => J (f i))
    exact ⟨d, a, hLaw, fun i j => (hCov i j).trans (J.inner_map_map (f i) (f j))⟩

/-- The torus white noise induced by one Euclidean white noise, with the
same noise evaluated on the lifted and zero-extended test. -/
def centeredPeriodicWhiteNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P) (L : ℝ) [Fact (0 < L)] :
    WhiteNoiseLaw (volume : Measure (PAMTorus L)) P :=
  W.comapIsometry (centeredTorusL2Embedding L)

private theorem centered_cell_coord_abs_le {L : ℝ} {y : Coordinates 4}
    (hy : y ∈ centeredFundamentalCell4 L) (j : Fin 4) : |y j| ≤ L / 2 := by
  have hj : y j ∈ Ico (-L / 2) (L / 2) := mem_univ_pi.mp hy j
  rw [abs_le]
  exact ⟨by linarith only [hj.1], hj.2.le⟩

private theorem space4_coord_norm_le (z : Coordinates 4) (j : Fin 4) : ‖z j‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mp le_rfl j

private theorem mem_centeredFundamentalCell4_of_norm_lt {L : ℝ} {y : Coordinates 4}
    (hy : ‖y‖ < L / 2) : y ∈ centeredFundamentalCell4 L := by
  apply mem_univ_pi.mpr
  intro j
  have h := (space4_coord_norm_le y j).trans_lt hy
  rw [Real.norm_eq_abs, abs_lt] at h
  exact ⟨by linarith only [h.1], h.2⟩

private theorem centered_cell_nonzero_lift_far {L R : ℝ} (hL : 0 < L) {x y : Coordinates 4}
    (hx : ‖x‖ + R < L / 2) (hy : y ∈ centeredFundamentalCell4 L) {k : Grid 4} (hk : k ≠ 0) :
    R < ‖x - y + gridPoint L k‖ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hk₁ : 1 ≤ |(k j : ℝ)| := by
    have h : (1 : ℤ) ≤ |k j| := by
      rcases lt_or_gt_of_ne hj with hn | hp
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp]; omega
    exact_mod_cast h
  by_contra! hNear
  have hShift : |x j - y j + L * (k j : ℝ)| ≤ R := by
    have h := (space4_coord_norm_le (x - y + gridPoint L k) j).trans hNear
    simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.sub_apply, gridPoint] using h
  have hDelta : |x j - y j| ≤ ‖x‖ + L / 2 := (abs_sub _ _).trans
    (add_le_add (by simpa only [Real.norm_eq_abs] using space4_coord_norm_le x j) (centered_cell_coord_abs_le hy j))
  have hLength : L ≤ |L * (k j : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hL.le]
    exact le_mul_of_one_le_right hL.le hk₁
  have hTri : |L * (k j : ℝ)| ≤ |x j - y j + L * (k j : ℝ)| + |x j - y j| := by
    simpa only [show x j - y j + L * (k j : ℝ) - (x j - y j) = L * (k j : ℝ) by ring] using
      abs_sub (x j - y j + L * (k j : ℝ)) (x j - y j)
  linarith only [hx, hShift, hDelta, hLength, hTri]

/-- In the interior, periodization and the centered-cell restriction of
the noise smear leave only the original Euclidean translate. -/
theorem centered_mollifier_test_pointwise {L R : ℝ} [hL : Fact (0 < L)]
    (φ : Coordinates 4 → ℝ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (x : Coordinates 4) (hx : ‖x‖ + R < L / 2) :
    (centeredFundamentalCell4 L).indicator
      (fun y => torusRealMollifier L φ (torusProjection4 L x - torusProjection4 L y)) = fun y => φ (x - y) := by
  funext y
  by_cases hy : y ∈ centeredFundamentalCell4 L
  · rw [indicator_of_mem hy]
    apply Complex.ofReal_injective
    rw [torusRealMollifier_cast, ← torusProjection4_sub, torusPeriodizedMollifier_projection, mollifierPeriodize,
      tsum_eq_single (0 : Grid 4)]
    · simp [gridPoint]
    · intro k hk
      rw [hSupport _ (centered_cell_nonzero_lift_far hL.out hx hy hk), Complex.ofReal_zero]
  · rw [indicator_of_not_mem hy]
    symm
    apply hSupport
    by_contra! hNear
    apply hy
    have hyNorm := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at hyNorm
    exact mem_centeredFundamentalCell4_of_norm_lt (by linarith only [hyNorm, hNear, hx])

private theorem euclideanMollifierNoiseTest_memLp {R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (x : Coordinates 4) : MemLp (fun y => φ (x - y)) 2 volume := by
  let S := Metric.closedBall x R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  letI : IsFiniteMeasure ((volume : Measure (Coordinates 4)).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x R).measure_lt_top⟩
  have hMem : MemLp (fun y => φ (x - y)) 2 (volume.restrict S) := MemLp.of_bound
    (hφ.comp (measurable_const.sub measurable_id)).aestronglyMeasurable B
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hB (x - y))
  have hId : S.indicator (fun y => φ (x - y)) = fun y => φ (x - y) := by
    funext y
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy _
    · rw [indicator_of_not_mem hy]
      symm
      apply hSupport
      exact lt_of_not_ge (fun h => hy (by simpa [S, Metric.mem_closedBall, dist_comm y x, dist_eq_norm] using h))
  exact hId ▸ (memLp_indicator_iff_restrict hS).mpr hMem

def euclideanMollifierNoiseTest {R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (x : Coordinates 4) : Lp ℝ 2 (volume : Measure (Coordinates 4)) :=
  (euclideanMollifierNoiseTest_memLp hφ hSupport hB x).toLp _

theorem euclideanMollifierNoiseTest_coe {R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) (x : Coordinates 4) :
    ⇑(euclideanMollifierNoiseTest hφ hSupport hB x) =ᵐ[volume] fun y => φ (x - y) := MemLp.coeFn_toLp _

theorem centeredTorusL2Embedding_mollifierNoiseTest {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (x : Coordinates 4) (hx : ‖x‖ + R < L / 2) :
    centeredTorusL2Embedding L (mollifierNoiseTest (torusRealMollifier_measurable hL hR hφ hSupport)
      (torusRealMollifier_abs_le hL hR hSupport hB) (torusProjection4 L x)) =
      euclideanMollifierNoiseTest hφ hSupport hB x := by
  let hMt := torusRealMollifier_measurable hL hR hφ hSupport
  let hBt := torusRealMollifier_abs_le hL hR hSupport hB
  let F := mollifierNoiseTest hMt hBt (torusProjection4 L x)
  have h := (torusProjection4_centered_measurePreserving L).quasiMeasurePreserving.ae_eq_comp
    (mollifierNoiseTest_coeFn hMt hBt (torusProjection4 L x))
  apply Lp.ext
  refine (centeredTorusL2Embedding_coe L F).trans ?_
  refine ((ae_eq_restrict_iff_indicator_ae_eq (centeredFundamentalCell4_measurable L)).mp h).trans ?_
  change (centeredFundamentalCell4 L).indicator (fun y =>
    torusRealMollifier L φ (torusProjection4 L x - torusProjection4 L y)) =ᵐ[volume] _
  rw [centered_mollifier_test_pointwise φ hSupport x hx]
  exact (euclideanMollifierNoiseTest_coe hφ hSupport hB x).symm

/-- The two smeared fields use the same evaluation of the same Euclidean
white noise at every point whose support lies inside the centered cell. -/
theorem centeredPeriodicWhiteNoise_mollifier_eq {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (x : Coordinates 4) (hx : ‖x‖ + R < L / 2) :
    (centeredPeriodicWhiteNoise W L).evaluate (mollifierNoiseTest (torusRealMollifier_measurable hL hR hφ hSupport)
      (torusRealMollifier_abs_le hL hR hSupport hB) (torusProjection4 L x)) =
      W.evaluate (euclideanMollifierNoiseTest hφ hSupport hB x) :=
  congrArg W.evaluate (centeredTorusL2Embedding_mollifierNoiseTest hL hR hφ hSupport hB x hx)

/-- Pointwise versions that are continuous in space agree simultaneously
throughout the interior, almost surely. -/
theorem centeredPeriodicWhiteNoise_continuous_versions_ae_eq {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P) {φ : Coordinates 4 → ℝ} (hφ : Measurable φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B)
    (ξE : Coordinates 4 → Ω → ℝ) (ξT : PAMTorus L → Ω → ℝ)
    (hE : ∀ x, ξE x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hφ hSupport hB x))
    (hT : ∀ z, ξT z =ᵐ[P] (centeredPeriodicWhiteNoise W L).evaluate
      (mollifierNoiseTest (torusRealMollifier_measurable hL hR hφ hSupport)
        (torusRealMollifier_abs_le hL hR hSupport hB) z))
    (hEc : ∀ ω, Continuous (fun x => ξE x ω)) (hTc : ∀ ω, Continuous (fun z => ξT z ω)) :
    ∀ᵐ ω ∂P, ∀ x : Coordinates 4, ‖x‖ + R < L / 2 → ξE x ω = ξT (torusProjection4 L x) ω := by
  let D := {x : Coordinates 4 | ‖x‖ + R < L / 2}
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense D
  letI : Countable S := hSc
  have hProj : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hOn : ∀ᵐ ω ∂P, ∀ z : S, ξE z.1.1 ω = ξT (torusProjection4 L z.1.1) ω := by
    refine eventually_countable_forall.mpr fun z => ?_
    have hSame := centeredPeriodicWhiteNoise_mollifier_eq hL hR W hφ hSupport hB z.1.1 z.1.2
    have hTx := hT (torusProjection4 L z.1.1)
    rw [hSame] at hTx
    exact (hE z.1.1).trans hTx.symm
  filter_upwards [hOn] with ω hω x hx
  have hd : DenseRange (fun z : S => (z : D)) := by simpa only [DenseRange, Subtype.range_coe] using hSd
  have hEcont : Continuous (fun x : D => ξE x.1 ω) := (hEc ω).comp continuous_subtype_val
  have hTcont : Continuous (fun x : D => ξT (torusProjection4 L x.1) ω) :=
    (hTc ω).comp (hProj.comp continuous_subtype_val)
  exact congrFun (hd.equalizer hEcont hTcont (funext hω)) (⟨x, hx⟩ : D)

end PAM4D
