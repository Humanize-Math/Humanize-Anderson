import PAM4D.WilsonMovingDensityContinuity
import PAM4D.WilsonTerminalMeanLimit
import PAM4D.WilsonCouplingContinuity

/-!
# Terminal extension of the actual Wilson Green path
-/

open Filter Finset Function MeasureTheory Metric Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T, ℂ) →L[ℂ] C(T, ℂ)

/-- Extend the finite heat cutoff by the genuine terminal Green
operator at and beyond the terminal endpoint of the Wilson clock. -/
def wilsonClosedGreen {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hm : 0 < (m * u).re)
    (ε ρ γ t : ℝ) : Op :=
  if t < wilsonFullEnd ε ρ γ then angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ t)
  else angledConvolutionResolvent4 L hu huRe m hm

set_option maxHeartbeats 850000 in
theorem wilsonClosedGreen_continuousOn {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hm : 0 < (m * u).re)
    {ε ρ γ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) :
    ContinuousOn (wilsonClosedGreen (L := L) hu huRe hm ε ρ γ) (Icc 0 (wilsonFullEnd ε ρ γ)) := by
  let t₁ := wilsonFullEnd ε ρ γ
  let K := wilsonClosedGreen (L := L) hu huRe hm ε ρ γ
  intro t ht
  by_cases ht₁ : t < t₁
  · let t₂ := (t + t₁) / 2
    have ht₂ : t < t₂ := by dsimp [t₂]; linarith
    have ht₂₁ : t₂ < t₁ := by dsimp [t₂]; linarith
    have hc : ContinuousOn (fun s : ℝ ↦ angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ s))
        (Icc 0 t₂) := by
      intro s hs
      let S := wilsonHeatTime ε ρ γ s
      have hD := angledConvolutionPath4_hasDerivAt L hu huRe m
        (s := S) (wilsonHeatTime_pos hε hγ (hs.2.trans_lt ht₂₁))
      have h : ContinuousAt (angledConvolutionPath4 L hu huRe m) S :=
        @HasDerivAt.continuousAt ℝ _ Op _ _ (angledConvolutionPath4 L hu huRe m)
          (angledConvolutionConnector4 L hu huRe m S) S hD
      change ContinuousWithinAt (angledConvolutionPath4 L hu huRe m ∘ wilsonHeatTime ε ρ γ) (Icc 0 t₂) s
      exact h.comp_continuousWithinAt (f := wilsonHeatTime ε ρ γ)
        (wilsonHeatTime_continuousOn_compact hε hρ hγ ht₂₁ s hs)
    have hCont : ContinuousWithinAt K (Icc 0 t₂) t := by
      exact (hc.congr fun (s : ℝ) (hs : s ∈ Icc 0 t₂) ↦
        if_pos (hs.2.trans_lt ht₂₁)) t ⟨ht.1,ht₂.le⟩
    have hNear : Icc 0 t₂ ∈ 𝓝[Icc 0 t₁] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₂)] with s h₁ h₂
      exact ⟨h₁.1, h₂.le⟩
    exact hCont.mono_of_mem_nhdsWithin hNear
  · have hEq : t = t₁ := le_antisymm ht.2 (le_of_not_gt ht₁)
    subst t
    have hLim := angledConvolutionPath4_wilson_terminal L hu huRe m hm ε ρ γ hγ
    have hNear : (fun s ↦ angledConvolutionPath4 L hu huRe m (wilsonHeatTime ε ρ γ s))
        =ᶠ[𝓝[<] t₁] K := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_pos hs).symm
    have hLeft : Tendsto K (𝓝[<] t₁) (𝓝 (K t₁)) := by
      rw [show K t₁ = angledConvolutionResolvent4 L hu huRe m hm from if_neg (lt_irrefl _)]
      exact hLim.congr' hNear
    have hIic : ContinuousWithinAt K (Iic t₁) t₁ := by
      rw [ContinuousWithinAt, ← Iio_union_right, nhdsWithin_union]
      exact tendsto_sup.2 ⟨hLeft, by simp only [nhdsWithin_singleton]; exact tendsto_pure_nhds _ _⟩
    exact hIic.mono inter_subset_right

section EndpointPath

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]
local notation "Z" => (V × Bool → T)

def wilsonEndpointCumulantOnGreen (K : V → ℝ → Op) (G Q : V → ℂ[X]) (M n : V → ℕ)
    {b : ℝ} (hb : 0 < b) (A : Ω → C(T, ℂ)) (q : ℝ × Z) : ℂ :=
  uvOrderedCumulant P fun i ω ↦
    uvBoundedComplexHeatConvolution L (b : ℂ) hb
      ((finiteVertex (M i + 1) (uvBoundedPotential (A ω) (G i) (Q i)) (C (K i q.1))).coeff
        (n i) (uvArityRightHeatProfile4 hb (q.2 (i,true)))) (q.2 (i,false))

theorem wilsonEndpointCumulantOnGreen_eq_clock {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : V → ℂ[X]) (M n : V → ℕ)
    {b : ℝ} (hb : 0 < b) (A : Ω → C(T, ℂ)) {ε ρ γ t : ℝ}
    (ht : t < wilsonFullEnd ε ρ γ) (z : Z) :
    wilsonEndpointCumulantOnGreen (P := P) (fun i ↦ wilsonClosedGreen hu huRe (hm i) ε ρ γ)
      G Q M n hb A (t,z) =
      wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n hb A (wilsonHeatTime ε ρ γ t,z) := by
  unfold wilsonEndpointCumulantOnGreen wilsonStochasticEndpointPath wilsonSampleEndpointPath
    wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
  simp only [wilsonClosedGreen, if_pos ht]

set_option maxHeartbeats 2200000 in
/-- Continuity of the actual cumulant with fixed exterior heat time
for an arbitrary continuous compact family of Green operators. -/
theorem wilsonEndpointCumulant_continuousOn_green {U : Set ℝ} (hU : IsCompact U)
    (K : V → ℝ → Op) (hK : ∀ i, ContinuousOn (K i) U)
    (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {b : ℝ} (hb : 0 < b)
    (A : Ω → C(T, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) :
    ContinuousOn (wilsonEndpointCumulantOnGreen (P := P) K G Q M n hb A) (U ×ˢ univ) := by
  let J := uvBoundedComplexHeatConvolution L (b : ℂ) hb
  let X (i : V) (q : ℝ × Z) (ω : Ω) :=
    J ((finiteVertex (M i + 1) (uvBoundedPotential (A ω) (G i) (Q i)) (C (K i q.1))).coeff
      (n i) (uvArityRightHeatProfile4 hb (q.2 (i,true)))) (q.2 (i,false))
  change ContinuousOn (fun q ↦ uvOrderedCumulant P (fun i ↦ X i q)) (U ×ˢ univ)
  have hR : Continuous (uvArityRightHeatProfile4 (L := L) hb) := wilsonEndpointRightHeat_continuous hb
  obtain ⟨R,hRBound⟩ := (isCompact_univ (X := T)).exists_bound_of_continuousOn hR.continuousOn
  let R₀ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hV (i : V) : ∃ (c : ℝ) (d : ℕ), 0 ≤ c ∧ ∀ t ∈ U, ∀ a : C(T, ℂ),
        ‖(finiteVertex (M i + 1) (uvBoundedPotential a (G i) (Q i)) (Polynomial.C (K i t))).coeff (n i)‖ ≤
          c * (1 + ‖a‖) ^ d := by
    obtain ⟨B,hB⟩ := hU.exists_bound_of_continuousOn (hK i)
    obtain ⟨r, hr⟩ := hU.isBounded.subset_ball (0 : ℝ)
    let K' (t : ℝ) : Op := if t ∈ U then K i t else 0
    have hK' (t : ℝ) : ‖K' t‖ ≤ max 1 B := by
      by_cases ht : t ∈ U
      · simpa only [K', if_pos ht] using (hB t ht).trans (le_max_right 1 B)
      · simp only [K', if_neg ht, norm_zero]
        exact zero_le_one.trans (le_max_left 1 B)
    have hEnv := uvBoundedVertexCoefficient_local_envelope (G i) (Q i) (M i) K'
      (fun _ ↦ 0) (s := 0) (ε := r) (k := max 1 B) (h := 1) (le_max_left 1 B) le_rfl
      (fun t _ ↦ hK' t) (fun _ _ ↦ by simp)
    obtain ⟨C,hC,d,hD⟩ := hEnv.2
    refine ⟨C,d,zero_le_one.trans hC,fun t ht a ↦ ?_⟩
    simpa only [K', if_pos ht] using (hD t (hr ht) a (n i) (hn i)).1
  choose c d hc hCV using hV
  have hC₀ (i : V) : 0 ≤ ‖J‖ * c i * R₀ := mul_nonneg (mul_nonneg (norm_nonneg _) (hc i)) hR₀
  let B (ω : Ω) := 1 + ∑ i, (‖J‖ * c i * R₀) * (1 + ‖A ω‖) ^ d i
  have hPowers (k : ℕ) : Integrable (fun ω ↦ B ω ^ k) P := by
    let E := ∑ i, d i
    let D := 1 + ∑ i, ‖J‖ * c i * R₀
    have hB (ω : Ω) : 0 ≤ B ω := by
      exact add_nonneg zero_le_one (sum_nonneg fun i _ ↦ mul_nonneg (hC₀ i) (by positivity))
    have hE (ω : Ω) : B ω ≤ D * (1 + ‖A ω‖) ^ E := by
      have hOne : 1 ≤ 1 + ‖A ω‖ := le_add_of_nonneg_right (norm_nonneg _)
      dsimp only [B, D]
      rw [add_mul, one_mul, sum_mul]
      apply add_le_add (one_le_pow₀ hOne)
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hOne (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)))
        (hC₀ i)
    have hBMeas : StronglyMeasurable B := stronglyMeasurable_const.add
      (Finset.stronglyMeasurable_sum _ fun i _ ↦ ((hA.norm.const_add 1).pow (d i)).const_mul _)
    refine ((hMom (E * k)).const_mul (D ^ k)).mono' (hBMeas.pow k).aestronglyMeasurable ?_
    exact .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hB ω) k), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (hB ω) (hE ω) _
  apply uvOrderedCumulant_continuousOn_of_sample_envelope X hPowers
  · intro i ω
    let U₀ : Op[X] := uvBoundedPotential (A ω) (G i) (Q i)
    have hV := (coefficientContinuousOn.finiteVertex (R := Op) (K := K i) (s := U) (hK i) (M i + 1) U₀) (n i)
    have hP : Continuous (fun z : Z ↦ uvArityRightHeatProfile4 hb (z (i,true))) := hR.comp (continuous_apply _)
    let e (q : ℝ × Z) := ((finiteVertex (M i + 1) U₀ (C (K i q.1))).coeff (n i),
      uvArityRightHeatProfile4 hb (q.2 (i,true)))
    have he : ContinuousOn e (U ×ˢ univ) :=
      (hV.comp continuous_fst.continuousOn (fun q hq ↦ hq.1)).prodMk
        (hP.comp continuous_snd).continuousOn
    have hA₁ : ContinuousOn (fun q : ℝ × Z ↦
        (finiteVertex (M i + 1) (uvBoundedPotential (A ω) (G i) (Q i))
          (C (K i q.1))).coeff (n i) (uvArityRightHeatProfile4 hb (q.2 (i,true)))) (U ×ˢ univ) := by
      exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := C(T, ℂ)) (F := C(T, ℂ))).continuous.comp_continuousOn he
    let e₀ (q : ℝ × Z) := (J ((e q).1 (e q).2), q.2 (i,false))
    have he₀ : ContinuousOn e₀ (U ×ˢ univ) :=
      (J.continuous.comp_continuousOn hA₁).prodMk ((continuous_apply _).comp continuous_snd).continuousOn
    exact continuous_eval.comp_continuousOn he₀
  · intro i q
    have hEnv := uvBoundedVertexCoefficient_local_envelope (G i) (Q i) (M i) (fun _ ↦ K i q.1)
      (fun _ ↦ 0) (s := 0) (ε := 1) (k := ‖K i q.1‖ + 1) (h := 1)
      (le_add_of_nonneg_left (norm_nonneg _)) le_rfl (fun _ _ ↦ le_add_of_nonneg_right zero_le_one)
      (fun _ _ ↦ by simp)
    let E : Op →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (q.2 (i,false))).comp
      (J.comp (ContinuousLinearMap.apply ℂ C(T, ℂ) (uvArityRightHeatProfile4 hb (q.2 (i,true)))))
    exact (E.continuous.comp_stronglyMeasurable ((hEnv.1 0 (n i)).1.comp_stronglyMeasurable hA)).measurable
  · intro i q hq ω
    let v := (finiteVertex (M i + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (K i q.1))).coeff (n i)
    let f := uvArityRightHeatProfile4 hb (q.2 (i,true))
    have h : ‖X i q ω‖ ≤ ‖J‖ * (‖v‖ * ‖f‖) :=
      ((J (v f)).norm_coe_le_norm _).trans ((J.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (v.le_opNorm f) (norm_nonneg J)))
    have hvf : ‖v‖ * ‖f‖ ≤ (c i * (1 + ‖A ω‖) ^ d i) * R₀ :=
      mul_le_mul (hCV i q.1 hq.1 (A ω)) ((hRBound _ (mem_univ _)).trans (le_max_left _ _))
        (norm_nonneg _) (mul_nonneg (hc i) (by positivity))
    refine h.trans ((mul_le_mul_of_nonneg_left hvf (norm_nonneg J)).trans ?_)
    rw [show ‖J‖ * ((c i * (1 + ‖A ω‖) ^ d i) * R₀) =
      (‖J‖ * c i * R₀) * (1 + ‖A ω‖) ^ d i by ring]
    have hSum : (‖J‖ * c i * R₀) * (1 + ‖A ω‖) ^ d i ≤
        ∑ j, (‖J‖ * c j * R₀) * (1 + ‖A ω‖) ^ d j :=
      Finset.single_le_sum (f := fun j ↦ (‖J‖ * c j * R₀) * (1 + ‖A ω‖) ^ d j)
        (fun j _ ↦ mul_nonneg (hC₀ j) (pow_nonneg (by positivity) (d j))) (mem_univ i)
    exact hSum.trans (le_add_of_nonneg_left zero_le_one)

end EndpointPath

end PAM4D
