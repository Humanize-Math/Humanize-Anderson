import FixedMass.PhysicalMixedCumulantNear

/-! Mixed effective/noise clustering on the original physical samples. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedCumulantFar_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_add_localization_bound {X Y : Ω → ℂ} {k : ℕ}
    (hk : 0 < k) (hX : Measurable X) (hY : Measurable Y) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hXB : eLpNorm X k P ≤ ENNReal.ofReal A) (hXY : eLpNorm (X - Y) k P ≤ ENNReal.ofReal B) :
    eLpNorm Y k P ≤ ENNReal.ofReal (A + B) := by
  have hk₁ : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h := eLpNorm_sub_le (μ := P) hX.aestronglyMeasurable (hX.sub hY).aestronglyMeasurable hk₁
  have hYS : X - (X - Y) = Y := by abel
  change eLpNorm (X - (X - Y)) k P ≤ eLpNorm X k P + eLpNorm (X - Y) k P at h
  rw [hYS] at h
  exact (h.trans (add_le_add hXB hXY)).trans_eq (ENNReal.ofReal_add hA hB).symm

theorem exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_exp_decay {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε r : ℝ} (_hε : 0 < ε) (hr : 0 < r), α * r ^ 2 ≤ 1 →
      ∀ (g : ℝ) (x y : UnitTorus) (k : ℕ),
      eLpNorm (scaledMicroscopicNoiseKernelSlot φ W ε g r (mul_pos hα (sq_pos_of_pos hr)) x y) k P ≤
        ENNReal.ofReal (B * Real.sqrt (2 * k) * |g| * Real.exp (-(dist x y / r))) := by
  obtain ⟨A,hA,h⟩ := exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_le (P := P) hα
  refine ⟨A * Real.exp (8*α), mul_nonneg hA (Real.exp_pos _).le, ?_⟩
  intro φ W ε r hε hr ht g x y k
  let d := dist x y / r
  have hExp : Real.exp (-(dist x y ^ 2) / (32 * (α * r ^ 2))) ≤ Real.exp (8*α) * Real.exp (-d) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hEq : -(dist x y ^ 2) / (32 * (α * r ^ 2)) = -d ^ 2 / (32*α) := by
      dsimp [d]
      field_simp [hr.ne', hα.ne']
      left
      ring
    rw [hEq, div_le_iff₀ (by positivity : 0 < 32*α)]
    nlinarith only [sq_nonneg (d - 16*α)]
  refine (h φ W hε hr ht g x y k).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by ring)

theorem exists_localizedScaledMicroscopicNoiseKernelSlot_Lp_exp_controls {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε r R : ℝ} (_hε : 0 < ε) (hr : 0 < r), α * r ^ 2 ≤ 1 → 64 * r ≤ R →
      ∀ (g : ℝ) (x y : UnitTorus),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let X := scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y
      let Y := localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht x y (R/(2*r))
      (∀ k : ℕ, MemLp Y k P) ∧
      (∀ k : ℕ, eLpNorm Y k P ≤ ENNReal.ofReal (B * Real.sqrt (2 * k) * |g|)) ∧
      ∀ k : ℕ, eLpNorm (X-Y) k P ≤ ENNReal.ofReal (B * Real.sqrt (2 * k) * |g| * Real.exp (-(R/r))) := by
  obtain ⟨A,hA,hDecay⟩ := exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_exp_decay (P := P) hα
  obtain ⟨C,hC,hErr⟩ := exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_localization_error_le (P := P) hα
  refine ⟨A+C,add_nonneg hA hC,?_⟩
  intro φ W ε r R hε hr ht₁ hR g x y ht X Y
  have hRr : 64 ≤ R/r := (le_div_iff₀ hr).2 hR
  have hRes : 0 ≤ R / (2*r) := div_nonneg ((mul_nonneg (by norm_num) hr.le).trans hR) (by positivity)
  have hX : Measurable X := measurable_scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y
  have hY : Measurable Y := measurable_localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht x y (R/(2*r))
  have hExp : Real.exp (-((R/(2*r)) ^ 2) / 16) ≤ Real.exp (-(R/r)) := by
    apply Real.exp_le_exp.mpr
    rw [show R / (2*r) = (R/r)/2 by ring]
    have h₀ : 0 ≤ R/r := by linarith
    have hprod := mul_le_mul_of_nonneg_right hRr h₀
    nlinarith only [hprod]
  have hEB (k : ℕ) : eLpNorm (X-Y) k P ≤ ENNReal.ofReal (C * Real.sqrt (2 * k) * |g| * Real.exp (-(R/r))) := by
    exact (hErr φ W hε hr ht₁ g x y hRes k).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp (by positivity)))
  have hYB (k : ℕ) : eLpNorm Y k P ≤ ENNReal.ofReal ((A+C) * Real.sqrt (2 * k) * |g|) := by
    by_cases hk : k = 0
    · subst k
      simp
    have hX0 : eLpNorm X k P ≤ ENNReal.ofReal (A * Real.sqrt (2 * k) * |g|) :=
      (hDecay φ W hε hr ht₁ g x y k).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg hr.le)))))
    have hE0 : eLpNorm (X-Y) k P ≤ ENNReal.ofReal (C * Real.sqrt (2 * k) * |g|) :=
      (hEB k).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith))))
    exact (eLpNorm_add_localization_bound (Nat.pos_of_ne_zero hk) hX hY (by positivity) (by positivity) hX0 hE0).trans_eq
      (by congr 1; ring)
  refine ⟨fun k ↦ ⟨hY.aestronglyMeasurable, (hYB k).trans_lt ENNReal.ofReal_lt_top⟩, hYB, fun k ↦ ?_⟩
  exact (hEB k).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_add_of_nonneg_left hA))

private theorem eLpNorm_le_probability_bound {Ξ : Type*} [MeasurableSpace Ξ]
    {Q : Measure Ξ} [IsProbabilityMeasure Q] {X : Ξ → ℂ} {b : ℝ} (k : ℕ)
    (hB : ∀ᵐ p ∂Q, ‖X p‖ ≤ b) : eLpNorm X k Q ≤ ENNReal.ofReal b := by
  have h := eLpNorm_le_of_ae_bound (p := (k : ℝ≥0∞)) hB
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using h

set_option maxHeartbeats 1650000 in
theorem exists_scaledPhysicalMixedCumulant_le_separated_groups {I : Type*} [Fintype I] {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r R M : ℝ} (hBclamp : 0 ≤ Bclamp) (_hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → r ≤ R / (32 * Real.pi) →
      0 ≤ M → ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      |coupling strength ε| ≤ 1 → R + screeningScheduleInputReach q ≤ M →
      ∀ (a b : I → UnitTorus) (isNoise : I → Bool), (∀ i, dist (b i) (a i) ≤ R / (32 * Real.pi)) →
      ∀ S : Finset I, S.Nonempty → (∃ i, i ∉ S) →
      (∀ i ∈ S, ∀ j ∉ S, Disjoint (Metric.closedBall (a i) (M+ε*φ.radius))
        (Metric.closedBall (a j) (M+ε*φ.radius))) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ‖uvOrderedCumulant μ (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε (coupling strength ε) hm hr hα U
        (isNoise i) (a i) (b i))‖ ≤ B * Real.exp (-γ*(R/r)) := by
  classical
  obtain ⟨A,γ₁,hA,hγ₁,hDecay⟩ := exists_scaledEffectiveKernelSlot_decay hm hδ hα
  obtain ⟨C,γ₂,hC,hγ₂,hError⟩ := exists_regionalEffectiveKernelSlot_error_uniform (P := P) hm hδ hα
  obtain ⟨Z,hZ,hLocal⟩ := exists_localizedScaledMicroscopicNoiseKernelSlot_Lp_exp_controls (P := P) hα
  let k := Fintype.card I
  let D := max A (max C (Z * Real.sqrt (2*k)))
  have hD : 0 ≤ D := hA.trans (le_max_left _ _)
  let γ := min γ₂ 1
  have hγ : 0 < γ := lt_min hγ₂ zero_lt_one
  let B₀ := (Fintype.card (I → Bool) : ℝ) * (cumulantWeightSum I * (D * D^(k-1)))
  have hWeight := cumulantWeightSum_nonneg I
  refine ⟨B₀,γ,by dsimp only [B₀]; positivity,hγ,?_⟩
  intro n φ W Bclamp ε r R M hBclamp hε hr hr₁ hπr hTime hRadius hM strength counterterm L q hg hReach
    a b isNoise hPair S hS hS' hDis μ U hGap
  let g := coupling strength ε
  let t := α*r^2
  let ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  let N := R/(2*r)
  let X (i : I) := scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (a i) (b i)
  let V (i : I) := regionalPointwiseScreening m hm hBclamp strength ε counterterm q (a i) R M U.bound
  let f (i : I) := regionalPointwiseInput φ W ε q (a i) R M
  let Z₀ (i : I) := scaledMicroscopicNoiseKernelSlot φ W ε g r ht (a i) (b i)
  let Z₁ (i : I) := localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht (a i) (b i) N
  let Y (i : I) (p : Ω × (Fin n → UnitTorusCandidate)) := if isNoise i then Z₁ i p.1
    else scaledEffectiveKernelSlot hm hr hα (V i) (a i) (b i) (f i p)
  have hX (i : I) : Measurable (X i) := measurable_scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (a i) (b i)
  have hZM (i : I) : Measurable (Z₁ i) := measurable_localizedScaledMicroscopicNoiseKernelSlot φ W ε g r ht (a i) (b i) N
  have hZM₀ (i : I) : Measurable (Z₀ i) := measurable_scaledMicroscopicNoiseKernelSlot φ W ε g r ht (a i) (b i)
  have hRead (i : I) : Measurable (scaledEffectiveKernelSlot hm hr hα (V i) (a i) (b i)) :=
    measurable_scaledEffectiveKernelSlot hm hr hα (V i) (a i) (b i)
  have hY (i : I) : Measurable (Y i) := by
    cases hi : isNoise i
    · simpa only [Y,hi,Bool.false_eq_true,if_false] using (hRead i).comp
        (measurable_regionalPointwiseInput φ W ε q (a i) R M hM)
    · simpa only [Y,hi,if_true] using (hZM i).comp measurable_fst
  have hRadius' : 64 * r ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp hRadius
    nlinarith only [h, Real.two_le_pi, mul_nonneg hr.le (show 0 ≤ Real.pi-2 by linarith [Real.two_le_pi])]
  have hR : 0 < R := (mul_pos (by norm_num) hr).trans_le hRadius'
  have ht₁ : α*r^2 ≤ 1 := by linarith only [hTime, ht.le]
  have hZMems (i : I) := hLocal φ W hε hr ht₁ hRadius' g (a i) (b i)
  have hPr := measurePreserving_physicalMixedHeatSlot_fst (P := P) L q
  have hVBound (i : I) : ∀ᵐ p ∂μ, ‖scaledEffectiveKernelSlot hm hr hα (V i) (a i) (b i) (f i p)‖ ≤ D := by
    filter_upwards [hGap] with p hp
    have hG : physicalScreeningGapAt m hm hr δ ((V i).operator (f i p)) :=
      regionalPointwiseScreening_gap φ W hm hr hBclamp strength ε counterterm q (a i) hM hReach p hp
    exact (hDecay hr hr₁ hπr hTime (V i) (f i p) hG (a i) (b i)).trans
      ((mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hγ₁.le) (div_nonneg dist_nonneg hr.le)))).trans (le_max_left _ _))
  have hMom (i : I) (p : ℕ) : MemLp (Y i) p μ := by
    cases hi : isNoise i
    · exact MemLp.of_bound (hY i).aestronglyMeasurable D (by simpa [Y,hi] using hVBound i)
    · simpa only [Y,hi,if_true,Function.comp_apply] using (hZMems i).1 p |>.comp_measurePreserving hPr
  have hLp (i : I) : eLpNorm (Y i) k μ ≤ ENNReal.ofReal D := by
    cases hi : isNoise i
    · exact eLpNorm_le_probability_bound k (by simpa [Y,hi] using hVBound i)
    · have hEq : Y i = Z₁ i ∘ Prod.fst := by funext p; simp [Y,hi]
      rw [hEq, eLpNorm_comp_measurePreserving (hZM i).aestronglyMeasurable hPr]
      refine ((hZMems i).2.1 k).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_le_of_le_one_right (by positivity) hg).trans ((le_max_right C _).trans (le_max_right A _))
  let d := D * Real.exp (-γ*(R/r))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdD : d ≤ D := mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg hR.le hr.le)))
  have hXY (i : I) : eLpNorm (X i - Y i) k μ ≤ ENNReal.ofReal d := by
    cases hi : isNoise i
    · have hErr : ∀ᵐ p ∂μ, ‖(X i-Y i) p‖ ≤ d := by
        filter_upwards [hGap] with p hp
        have h₀ := hError φ W hBclamp hr hr₁ hπr hTime hRadius hM strength ε counterterm q hReach
          (a i) (a i) (b i) (by rw [dist_self]; positivity) (hPair i) p hp
        have hExp : Real.exp (-γ₂ * (R/r)) ≤ Real.exp (-γ * (R/r)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (div_nonneg hR.le hr.le))
        have hPure : ‖(X i-Y i) p‖ ≤ C * Real.exp (-γ₂ * (R/r)) := by
          simpa [X,Y,scaledPhysicalMixedHeatSlot,hi] using h₀
        exact hPure.trans (mul_le_mul ((le_max_left C _).trans (le_max_right A _)) hExp (Real.exp_pos _).le hD)
      exact eLpNorm_le_probability_bound k hErr
    · have hEq : X i - Y i = (Z₀ i - Z₁ i) ∘ Prod.fst := by funext p; simp [X,Y,scaledPhysicalMixedHeatSlot,hi,Z₀,t,ht]
      have hZDiff : Measurable (Z₀ i - Z₁ i) := (hZM₀ i).sub (hZM i)
      rw [hEq, eLpNorm_comp_measurePreserving hZDiff.aestronglyMeasurable hPr]
      refine ((hZMems i).2.2 k).trans (ENNReal.ofReal_le_ofReal ?_)
      have hExp : Real.exp (-(R/r)) ≤ Real.exp (-γ * (R/r)) :=
        Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right γ₂ 1)) (div_nonneg hR.le hr.le))
      exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hg).trans
        ((le_max_right C _).trans (le_max_right A _))) hExp (Real.exp_pos _).le hD
  have hNReach : (N + 1) * Real.sqrt t ≤ M := by
    have hT : Real.sqrt t ≤ r := by
      rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt (mul_le_of_le_one_left (sq_nonneg _) hα₁)
    have hN : 0 ≤ N := div_nonneg hR.le (by positivity)
    have hGeom : (N+1)*r ≤ R := by
      have hEq : N*r = R/2 := by dsimp only [N]; field_simp [hr.ne']; ring
      rw [add_mul, hEq, one_mul]
      linarith only [hRadius',hr.le]
    have hMR : R ≤ M := (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ ScreeningRadius.inputReach_nonneg _)).trans hReach
    exact ((mul_le_mul_of_nonneg_left hT (by positivity)).trans hGeom).trans hMR
  have hIndData := indepFun_regionalPointwiseInputs_with_localizedScaledMicroscopicNoise φ W hε ht g r L q
    (fun i : S ↦ a i.1) (fun i : S ↦ b i.1) (fun j : {i // i ∉ S} ↦ a j.1) (fun j : {i // i ∉ S} ↦ b j.1)
    (fun _ ↦ R) (fun _ ↦ M) (fun _ ↦ N) (fun _ ↦ R) (fun _ ↦ M) (fun _ ↦ N)
    (fun _ ↦ hM) (fun _ ↦ hM) (fun _ ↦ hReach) (fun _ ↦ hReach) (fun _ ↦ hNReach) (fun _ ↦ hNReach)
    (fun i j ↦ hDis i.1 i.2 j.1 j.2)
  let read (p : ∀ i : S, RegionalPointwiseInput n (a i.1) M × ℂ) (i : S) :=
    if isNoise i.1 then (p i).2 else scaledEffectiveKernelSlot hm hr hα (V i.1) (a i.1) (b i.1) (p i).1
  let read' (p : ∀ i : {i // i ∉ S}, RegionalPointwiseInput n (a i.1) M × ℂ) (i : {i // i ∉ S}) :=
    if isNoise i.1 then (p i).2 else scaledEffectiveKernelSlot hm hr hα (V i.1) (a i.1) (b i.1) (p i).1
  have hRead₁ : Measurable read := measurable_pi_lambda _ fun i ↦ by
    cases hi : isNoise i.1
    · simpa [read,hi] using (hRead i.1).comp (measurable_fst.comp (measurable_pi_apply i))
    · simpa [read,hi] using measurable_snd.comp (measurable_pi_apply i)
  have hRead₂ : Measurable read' := measurable_pi_lambda _ fun i ↦ by
    cases hi : isNoise i.1
    · simpa [read',hi] using (hRead i.1).comp (measurable_fst.comp (measurable_pi_apply i))
    · simpa [read',hi] using measurable_snd.comp (measurable_pi_apply i)
  have hInd : IndepFun (fun ω (i : S) ↦ Y i.1 ω) (fun ω (i : {i // i ∉ S}) ↦ Y i.1 ω) μ :=
    hIndData.comp hRead₁ hRead₂
  exact (norm_uvOrderedCumulant_le_of_indepFun_approximation X Y hX hY hMom S hS hS' hInd hd hdD hLp hXY).trans_eq
    (by dsimp only [B₀,d,k]; ring)

set_option maxHeartbeats 850000 in
theorem exists_scaledPhysicalMixedCumulant_le_of_one_far_slot {I : Type*} [Fintype I] {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε r g : ℝ} (_hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → |g| ≤ 1 →
      ∀ (L : ℝ) (q : Fin n → ScreeningRadius)
      (U : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate))),
      let μ := physicalScreeningProductLaw P L q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (a b : I → UnitTorus) (isNoise : I → Bool) (i : I),
      ‖uvOrderedCumulant μ (fun j ↦ scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U
        (isNoise j) (a j) (b j))‖ ≤ B * Real.exp (-γ*(dist (a i) (b i)/r)) := by
  classical
  obtain ⟨A,γ₁,hA,hγ₁,hDecay⟩ := exists_scaledEffectiveKernelSlot_decay hm hδ hα
  obtain ⟨C,hC,hNoise⟩ := exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_exp_decay (P := P) hα
  let k := Fintype.card I
  let D := max A (C * Real.sqrt (2*k))
  have hD : 0 ≤ D := hA.trans (le_max_left _ _)
  let γ := min γ₁ 1
  refine ⟨cumulantWeightSum I * D^k,γ,mul_nonneg (cumulantWeightSum_nonneg I) (pow_nonneg hD _),
    lt_min hγ₁ zero_lt_one,?_⟩
  intro n φ W ε r g hε hr hr₁ hπr hTime hg L q U μ hGap a b isNoise i
  let X (j : I) := scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise j) (a j) (b j)
  let d (j : I) := if j = i then D * Real.exp (-γ*(dist (a i) (b i)/r)) else D
  have hX (j : I) : Measurable (X j) := measurable_scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise j) (a j) (b j)
  have hPr := measurePreserving_physicalMixedHeatSlot_fst (P := P) L q
  have ht₁ : α*r^2 ≤ 1 := by linarith only [hTime, mul_nonneg hα.le (sq_nonneg r)]
  have hCommon (j : I) : eLpNorm (X j) k μ ≤ ENNReal.ofReal (D * Real.exp (-γ*(dist (a j) (b j)/r))) := by
    cases hj : isNoise j
    · have hLp : ∀ᵐ p ∂μ, ‖X j p‖ ≤ D * Real.exp (-γ*(dist (a j) (b j)/r)) := by
        filter_upwards [hGap] with p hp
        have h := hDecay hr hr₁ hπr hTime U p hp (a j) (b j)
        refine (show ‖X j p‖ ≤ A * Real.exp (-γ₁*(dist (a j) (b j)/r)) from by
          simpa only [X,scaledPhysicalMixedHeatSlot,hj,Bool.false_eq_true,if_false] using h).trans ?_
        exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_left _ _)) (div_nonneg dist_nonneg hr.le))) (Real.exp_nonneg _) hD
      exact eLpNorm_le_probability_bound k hLp
    · let Z := scaledMicroscopicNoiseKernelSlot φ W ε g r (mul_pos hα (sq_pos_of_pos hr)) (a j) (b j)
      have hEq : X j = Z ∘ Prod.fst := by funext p; simp [X,scaledPhysicalMixedHeatSlot,hj,Z]
      rw [hEq, eLpNorm_comp_measurePreserving
        (measurable_scaledMicroscopicNoiseKernelSlot φ W ε g r (mul_pos hα (sq_pos_of_pos hr)) (a j) (b j)).aestronglyMeasurable hPr]
      refine (hNoise φ W hε hr ht₁ g (a j) (b j) k).trans (ENNReal.ofReal_le_ofReal ?_)
      have hExp : Real.exp (-(dist (a j) (b j)/r)) ≤ Real.exp (-γ*(dist (a j) (b j)/r)) :=
        Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right γ₁ 1)) (div_nonneg dist_nonneg hr.le))
      exact mul_le_mul ((mul_le_of_le_one_right (by positivity) hg).trans (le_max_right _ _)) hExp (Real.exp_nonneg _) hD
  have hd (j : I) : 0 ≤ d j := by dsimp [d]; split <;> positivity
  have hXB (j : I) : eLpNorm (X j) k μ ≤ ENNReal.ofReal (d j) := by
    by_cases hj : j = i
    · subst j
      simpa [d] using hCommon i
    · have he : Real.exp (-γ*(dist (a j) (b j)/r)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_min hγ₁.le zero_le_one))
          (div_nonneg dist_nonneg hr.le))
      exact (hCommon j).trans (ENNReal.ofReal_le_ofReal (by simp only [d, if_neg hj]; exact mul_le_of_le_one_right hD he))
  refine (norm_uvOrderedCumulant_le_of_slotLpBounds X hX d hd hXB).trans_eq ?_
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
  have hRest : (∏ j ∈ (Finset.univ : Finset I).erase i, d j) = D ^ (k-1) := by
    rw [show k = Fintype.card I from rfl, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i), ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ if_neg (Finset.mem_erase.mp hj).1
  rw [hRest,show d i = D*Real.exp (-γ*(dist (a i) (b i)/r)) from if_pos rfl]
  have hCard : 0 < k := Fintype.card_pos_iff.mpr ⟨i⟩
  calc
    _ = cumulantWeightSum I * D^((k-1)+1) * Real.exp (-γ*(dist (a i) (b i)/r)) := by rw [pow_succ]; ring
    _ = _ := by rw [show (k-1)+1 = k by omega]

end FixedMass
