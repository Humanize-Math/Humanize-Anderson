import PAM4D.TaggedEndpointCumulantDerivative
import PAM4D.WilsonEndpointHierarchy

/-!
# Integration of the actual frozen-radius Wilson split source
-/

open Filter Function MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω V Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype V]
variable {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} [Fact (0 < L)]

private theorem measuredEndpointOperator_test {A : Ω → C(PAMTorus L, ℂ)} (hA : StronglyMeasurable A)
    (U : C(PAMTorus L, ℂ) → C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) (hU : Continuous U)
    (S : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) {τ : ℝ} (hτ : 0 < τ)
    (x y : Z → PAMTorus L) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p : Z × Ω => S (U (A p.2) (uvArityRightHeatProfile4 hτ (y p.1))) (x p.1)) := by
  let T := PAMTorus L
  letI : MeasurableSpace C(T, ℂ) := borel _
  letI : BorelSpace C(T, ℂ) := ⟨rfl⟩
  let W (p : C(T, ℂ) × T × T) := S (U p.1 (uvArityRightHeatProfile4 hτ p.2.2)) p.2.1
  have hEval : Continuous (fun p : C(T, ℂ) × T => p.1 p.2) := continuous_eval
  have hW : Continuous W := hEval.comp
    ((S.continuous.comp ((hU.comp continuous_fst).clm_apply
      ((uvArityRightHeatProfile4_continuous hτ).comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd))
  have hLift : Measurable (fun p : Z × Ω => (A p.2, x p.1, y p.1)) :=
    (hA.measurable.comp measurable_snd).prodMk ((hx.comp measurable_fst).prodMk (hy.comp measurable_fst))
  change Measurable (W ∘ (fun p : Z × Ω => (A p.2, x p.1, y p.1)))
  exact hW.measurable.comp hLift

private theorem endpointOperator_test_norm (S U : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ))
    (f : C(PAMTorus L, ℂ)) (x : PAMTorus L) : ‖S (U f) x‖ ≤ ‖S‖ * ‖f‖ * ‖U‖ := by
  calc
    _ ≤ ‖S (U f)‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖S‖ * (‖U‖ * ‖f‖) := (S.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg S))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
/-- The derivative of the integrated endpoint cumulant in physical heat
time. Both actual external heat profiles are fixed at the observation
radius, and every stochastic tangent has one common moment envelope. -/
theorem wilsonEndpointCumulant_integral_hasDerivAt_heat_time {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) (μ : Measure Z) [IsFiniteMeasure μ]
    (x y : V → Z → PAMTorus L) (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i)) :
    let X (i : V) (r : ℝ) (z : Z) (ω : Ω) :=
      wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) (n i) hτ r (A ω) (x i z) (y i z)
    let Y (i : V) (r : ℝ) (z : Z) (ω : Ω) :=
      uvAngledTestedVertexTangent L hu huRe (m i) (G i) (Q i) (M i) (n i)
        (uvBoundedComplexHeatConvolution L (τ : ℂ) hτ) (uvArityRightHeatProfile4 hτ (y i z)) (x i z) r (A ω)
    HasDerivAt (fun r => ∫ z, uvOrderedCumulant P (fun i => X i r z) ∂μ)
      (∫ z, ∑ i, uvOrderedCumulant P (update (fun j => X j s z) i (Y i s z)) ∂μ) s := by
  intro X Y
  let T := PAMTorus L
  let K (i : V) := angledConvolutionPath4 L hu huRe (m i)
  let H (i : V) := angledConvolutionConnector4 L hu huRe (m i)
  let S := uvBoundedComplexHeatConvolution L (τ : ℂ) hτ
  let R := uvArityRightHeatProfile4 (L := L) hτ
  let k (i : V) := 1 + ‖K i s‖
  let h (i : V) := 1 + ‖H i s‖
  have hLoc (i : V) : ∀ᶠ r in 𝓝 s, ‖K i r‖ ≤ k i ∧ ‖H i r‖ ≤ h i := by
    have hK := HasDerivAt.continuousAt (f := K i) (f' := H i s) (x := s)
      (angledConvolutionPath4_hasDerivAt L hu huRe (m i) hs)
    have hH := angledConvolutionConnector4_continuousAt L hu huRe (m i) hs
    have hkS : Iio (k i) ∈ 𝓝 ‖K i s‖ := Iio_mem_nhds (lt_one_add _)
    have hhS : Iio (h i) ∈ 𝓝 ‖H i s‖ := Iio_mem_nhds (lt_one_add _)
    exact ((hK.norm.tendsto.eventually hkS).and (hH.norm.tendsto.eventually hhS)).mono
      (fun _ q => ⟨q.1.le, q.2.le⟩)
  have hPos : ∀ᶠ r in 𝓝 s, 0 < r := Ioi_mem_nhds hs
  obtain ⟨ε,hε,hNb⟩ := Metric.mem_nhds_iff.mp (hPos.and (eventually_all.mpr hLoc))
  let W (i : V) (r : ℝ) (a : C(T, ℂ)) :=
    finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i)) (C (K i r))
  let D (i : V) (r : ℝ) (a : C(T, ℂ)) := W i r a * C (H i r) * W i r a
  have hW (i : V) := uvBoundedVertexCoefficient_local_envelope (T := T) (G i) (Q i) (M i) (K i) (H i)
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
    (fun r hr => (hNb hr).2 i |>.1) (fun r hr => (hNb hr).2 i |>.2)
  have hX (i : V) (r : ℝ) : Measurable (Function.uncurry (X i r)) :=
    measuredEndpointOperator_test hA (fun a => (W i r a).coeff (n i)) ((hW i).1 r (n i)).1 S hτ
      (x i) (y i) (hx i) (hy i)
  have hY (i : V) (r : ℝ) : Measurable (Function.uncurry (Y i r)) :=
    measuredEndpointOperator_test hA (fun a => (D i r a).coeff (n i)) ((hW i).1 r (n i)).2 S hτ
      (x i) (y i) (hx i) (hy i)
  obtain ⟨b,hb⟩ := (isCompact_range (uvArityRightHeatProfile4_continuous (L := L) hτ).norm).bddAbove
  have hb₀ : 0 ≤ b := (norm_nonneg (R 0)).trans (hb (mem_range_self 0))
  choose c hc d hD using fun i => (hW i).2
  let c' (i : V) : ℝ := ‖S‖ * b * c i
  let C := ∑ i, c' i
  let e := ∑ i, d i
  let B (ω : Ω) := C * (1 + ‖A ω‖) ^ e
  have hc' (i : V) : 0 ≤ c' i := mul_nonneg (mul_nonneg (norm_nonneg S) hb₀) (zero_le_one.trans (hc i))
  have hC : 0 ≤ C := sum_nonneg fun i _ => hc' i
  have hcSum (i : V) : c' i ≤ C := single_le_sum (f := c') (fun j _ => hc' j) (mem_univ i)
  have hdSum (i : V) : d i ≤ e := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hBI (j : ℕ) : Integrable (fun ω => B ω ^ j) P := by
    simpa only [B, mul_pow, ← pow_mul] using (hMom (e * j)).const_mul (C ^ j)
  have hTest (i : V) (z : Z) (ω : Ω) (U : C(T, ℂ) →L[ℂ] C(T, ℂ))
      (hU : ‖U‖ ≤ c i * (1 + ‖A ω‖) ^ d i) : ‖S (U (R (y i z))) (x i z)‖ ≤ B ω := by
    have hP : (1 + ‖A ω‖) ^ d i ≤ (1 + ‖A ω‖) ^ e :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (hdSum i)
    calc
      _ ≤ ‖S‖ * ‖R (y i z)‖ * ‖U‖ := endpointOperator_test_norm _ _ _ _
      _ ≤ ‖S‖ * b * (c i * (1 + ‖A ω‖) ^ d i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hb (mem_range_self _)) (norm_nonneg S)) hU
          (norm_nonneg U) (by positivity)
      _ = c' i * (1 + ‖A ω‖) ^ d i := by dsimp [c']; ring
      _ ≤ B ω := mul_le_mul (hcSum i) hP (by positivity) hC
  apply uvEndpointCumulant_integral_hasDerivAt μ X Y hε (B := B) (fun ω => by dsimp [B]; positivity)
    hBI hX hY
  · intro i r hr z ω
    have hCoef := hD i r hr (A ω) (n i) (hn i)
    exact ⟨hTest i z ω _ hCoef.1, hTest i z ω _ hCoef.2⟩
  · intro i r hr z ω
    exact angledSmoothedVertexCoefficient_hasDerivAt L hu huRe (m i) (Nat.lt_succ.mpr (hn i))
      (A ω) (hG i) (hQ i) S (R (y i z)) (x i z) (hNb hr).1

/-- Source formed by testing the physical daughter profiles against a
connector of the same slot's mass. -/
def wilsonEndpointSourceWithConnector4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ)
    (s : ℝ) (A : Ω → C(PAMTorus L, ℂ)) (x y : V → PAMTorus L) (H : V → PAMTorus L → ℂ) : ℂ :=
  let X (i : V) (ω : Ω) := wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) (n i) hτ s (A ω) (x i) (y i)
  let l (i : V) (j : ℕ) (η : PAMTorus L) (ω : Ω) :=
    wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) j hτ s (A ω) (x i) η
  let r (i : V) (j : ℕ) (ζ : PAMTorus L) (ω : Ω) :=
    wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i) (M i) j hτ s (A ω) ζ (y i)
  ∑ i, ∫ z : PAMTorus L × PAMTorus L, ∑ j : {ab // ab ∈ antidiagonal (n i)},
    H i (z.1 - z.2) *
      (wilsonTwoRootDensity (P := P) X (l i j.1.1 z.1) (r i j.1.2 z.2) (hierarchyRemaining i) +
        ∑ B ∈ (hierarchyRemaining i).powerset,
          wilsonOneRootDensity (P := P) X (l i j.1.1 z.1) B *
            wilsonOneRootDensity (P := P) X (r i j.1.2 z.2) (hierarchyRemaining i \ B)) ∂(volume.prod volume)

/-- The pointwise Wilson source through the physical deconvolved
connector at the current clock time. -/
def wilsonFrozenEndpointSource4 {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ)
    (ρ γ δ s : ℝ) (A : Ω → C(PAMTorus L, ℂ)) (x y : V → PAMTorus L) : ℂ :=
  wilsonEndpointSourceWithConnector4 (P := P) hu huRe m G Q M n hτ s A x y
    (fun i => compactTorusAngledWilsonConnector L ρ γ δ s u (m i))

set_option maxHeartbeats 600000 in
/-- The derivative of the integrated physical Wilson cumulant is the
integral of its actual frozen-radius pointwise full split. -/
theorem wilsonEndpointCumulant_integral_hasDerivAt_frozen_radius [MeasurableSingletonClass Z]
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i)) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) (μ : Measure Z) [IsFiniteMeasure μ]
    (x y : V → Z → PAMTorus L) (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ)
    (hθ : 0 < (u * (wilsonHeatTime ε ρ γ t : ℂ) -
      (2 * δ * wilsonRadius ρ γ (wilsonHeatTime ε ρ γ t) ^ 2 : ℝ)).re) :
    let s := wilsonHeatTime ε ρ γ t
    let R := wilsonRadius ρ γ s
    let hτ : 0 < δ * R ^ 2 := by
      have hR : 0 < R := by dsimp [R,s]; rw [wilsonRadius_heatTime hε hρ hγ ht]; positivity
      positivity
    let X (i : V) (r : ℝ) (z : Z) (ω : Ω) := wilsonSmoothedVertexEndpoint hu huRe (m i) (G i) (Q i)
      (M i) (n i) hτ r (A ω) (x i z) (y i z)
    HasDerivAt (fun v => ∫ z, uvOrderedCumulant P (fun i => X i (wilsonHeatTime ε ρ γ v) z) ∂μ)
      (∫ z, wilsonFrozenEndpointSource4 (P := P) hu huRe m G Q M n hτ ρ γ δ s A
        (fun i => x i z) (fun i => y i z) ∂μ) t := by
  intro s R hτ X
  have hs : 0 < s := wilsonHeatTime_pos hε hγ ht
  let Y (i : V) (z : Z) (ω : Ω) :=
    uvAngledTestedVertexTangent L hu huRe (m i) (G i) (Q i) (M i) (n i)
      (uvBoundedComplexHeatConvolution L ((δ * R ^ 2 : ℝ) : ℂ) hτ)
      (uvArityRightHeatProfile4 hτ (y i z)) (x i z) s (A ω)
  let D (z : Z) := ∑ i, uvOrderedCumulant P (update (fun j => X j s z) i (Y i z))
  have hHeat (ν : Measure Z) [IsFiniteMeasure ν] :
      HasDerivAt (fun v => ∫ z, uvOrderedCumulant P (fun i => X i v z) ∂ν) (∫ z, D z ∂ν) s :=
    wilsonEndpointCumulant_integral_hasDerivAt_heat_time hu huRe m hG hQ M n hn hs hτ A hA hMom ν x y hx hy
  have hClock := wilsonHeatTime_hasDerivAt hε hρ hγ ht hcorner
  have hInt₀ := (hHeat μ).scomp t hClock
  have hInt : HasDerivAt (fun v => ∫ z, uvOrderedCumulant P (fun i => X i (wilsonHeatTime ε ρ γ v) z) ∂μ)
      (wilsonClockJacobian ρ γ s • (∫ z, D z ∂μ)) t := hInt₀
  have hPoint (z : Z) : wilsonClockJacobian ρ γ s • D z = wilsonFrozenEndpointSource4 (P := P) hu huRe m G Q
      M n hτ ρ γ δ s A (fun i => x i z) (fun i => y i z) := by
    have hD₀ : HasDerivAt (fun v => uvOrderedCumulant P (fun i => X i v z)) (D z) s := by
      simpa only [X,Y,D,integral_dirac] using hHeat (Measure.dirac z)
    have hD₁ := hD₀.scomp t hClock
    have hF := wilsonEndpointCumulant_hasDerivAt_frozen_radius hu huRe m hG hQ M n hn A hA hMom
      (fun i => x i z) (fun i => y i z) hε hρ hγ hδ ht hcorner hθ
    exact hD₁.unique hF
  apply hInt.congr_deriv
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall hPoint)

end PAM4D
