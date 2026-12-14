import PAM4D.TaggedThirdPrincipalDuhamel
import PAM4D.WilsonProjectedNormContinuity

/-! Joint continuity of the moving and fixed smoothing of the actual raw third measures. -/

open Function MeasureTheory Set
open scoped ContinuousMap

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)

omit [Fact (0 < L)] in
theorem taggedThirdRelativePlacement_continuous (q : Fin 3) (flip : Bool) :
    Continuous (fun d : T => taggedThirdRelativePlacement d q flip) := by
  apply continuous_pi
  intro j
  have h (d : T) : taggedThirdRelativePlacement d q flip =
      taggedDiagonalSplitRelative4 q flip (fun _ => 0,fun _ => d) := by
    funext j
    fin_cases q <;> cases flip <;> fin_cases j <;> rfl
  simp_rw [h]
  fin_cases q <;> cases flip <;> fin_cases j <;>
    first | exact (continuous_const : Continuous (fun _ : T => (0:T))).sub continuous_const
          | exact (continuous_const : Continuous (fun _ : T => (0:T))).sub continuous_id
          | exact (continuous_id : Continuous (fun d : T => d)).sub continuous_const
          | exact (continuous_id : Continuous (fun d : T => d)).sub continuous_id

set_option maxHeartbeats 1800000 in
theorem taggedFreeThirdSmoothing4_joint_continuous {S : Type} [TopologicalSpace S]
    (s τ : S → ℝ) (x : S → Z) (hs : Continuous s) (hτ : Continuous τ) (hx : Continuous x)
    (hs₀ : ∀ v, 0 < s v) (hτ₀ : ∀ v, 0 < τ v) (q : Fin 3) (flip : Bool) :
    Continuous (fun v => compactRelativeMeasureSmoothing4 L (τ v) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1) (x v)) ∧
      Continuous (fun v => compactRelativeMeasureSmoothing4 L (τ v)
        (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1) (x v)) := by
  let g (v : S) (d : T) := (compactDiagonalProfile4 L (τ v) (x v-taggedThirdRelativePlacement (-d) q flip):ℂ)
  have hg : Continuous (uncurry g) := by
    let M (p : S×T) := (τ p.1,x p.1-taggedThirdRelativePlacement (-p.2) q flip)
    have hM : Continuous M := (hτ.comp continuous_fst).prodMk ((hx.comp continuous_fst).sub
      ((taggedThirdRelativePlacement_continuous q flip).comp continuous_snd.neg))
    have hAt (p : S×T) : ContinuousAt (fun q' : ℝ×Z => (compactDiagonalProfile4 L q'.1 q'.2:ℂ)) (M p) := by
      let S₀ := Ioi (0:ℝ) ×ˢ (univ : Set Z)
      have hMp : M p ∈ S₀ := ⟨hτ₀ p.1,mem_univ _⟩
      have hC : ContinuousOn (fun a : ℝ×Z => (compactDiagonalProfile4 L a.1 a.2:ℂ)) S₀ :=
        Complex.continuous_ofReal.comp_continuousOn wilsonCompactDiagonalProfile4_joint_continuousOn
      have hOpen : IsOpen S₀ := isOpen_Ioi.prod isOpen_univ
      exact (hC (M p) hMp).continuousAt (hOpen.mem_nhds hMp)
    exact continuous_iff_continuousAt.mpr fun p => (hAt p).comp hM.continuousAt
  have hgC (v : S) : Continuous (g v) := by
    change Continuous ((uncurry g) ∘ (fun z : T => (v,z)))
    exact hg.comp (continuous_const.prodMk continuous_id)
  let K (v : S) : C(T,ℂ) := ⟨g v,hgC v⟩
  have hK : Continuous K := ContinuousMap.continuous_of_continuous_uncurry K (by
    change Continuous (uncurry g)
    exact hg)
  let U := angledConvolutionPath4 L (u := 1) (by simp) (by simp) 0
  let V := angledConvolutionConnector4 L (u := 1) (by simp) (by simp) 0
  have hU : Continuous (U ∘ s) := continuous_iff_continuousAt.mpr fun v => by
    have h : HasDerivAt U (V (s v)) (s v) :=
      angledConvolutionPath4_hasDerivAt L (u := 1) (by simp) (by simp) 0 (hs₀ v)
    have h' := HasDerivAt.continuousAt (𝕜 := ℝ) (f := U) (f' := V (s v)) h
    exact ContinuousAt.comp (f := s) (x := v) h' hs.continuousAt
  have hV : Continuous (V ∘ s) := continuous_iff_continuousAt.mpr fun v => by
    have h : ContinuousAt V (s v) :=
      angledConvolutionConnector4_continuousAt L (u := 1) (by simp) (by simp) 0 (hs₀ v)
    exact ContinuousAt.comp (f := s) (x := v) h hs.continuousAt
  let E : C(T,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (0 : T)
  have hUC : Continuous (fun v => E (U (s v) (K v))) := E.continuous.comp (hU.clm_apply hK)
  have hVC : Continuous (fun v => (2*s v) • E (V (s v) (K v))) :=
    (continuous_const.mul hs).smul (E.continuous.comp (hV.clm_apply hK))
  have hEvalU (v : S) : E (U (s v) (K v)) =
      ∫ d : T, angledHeatPath4 L 1 0 (s v) d * g v (0-d) := rfl
  have hEvalV (v : S) : E (V (s v) (K v)) =
      ∫ d : T, angledHeatPathIntegrand4 L 1 0 (s v) d * g v (0-d) := rfl
  constructor
  · apply hUC.congr
    intro v
    let ψ (y : Z) := (compactDiagonalProfile4 L (τ v) (x v-y) : ℂ)
    have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp
      ((compactDiagonalProfile4_measurable L _).comp (measurable_const.sub measurable_id))
    rw [hEvalU]
    change (∫ d : T, angledHeatPath4 L 1 0 (s v) d * g v (0-d)) =
      ∫ y, ψ y * 1 ∂taggedFreeThirdRaw4 (s v) q flip
    simp_rw [mul_one]
    rw [taggedFreeThirdRaw4_test (s v) q flip hψ]
    simp only [g,ψ,zero_sub,neg_neg]
  · apply hVC.congr
    intro v
    let ψ (y : Z) := (compactDiagonalProfile4 L (τ v) (x v-y) : ℂ)
    have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp
      ((compactDiagonalProfile4_measurable L _).comp (measurable_const.sub measurable_id))
    rw [hEvalV]
    change (2*s v) • (∫ d : T, angledHeatPathIntegrand4 L 1 0 (s v) d * g v (0-d)) =
      ∫ y, ψ y * 1 ∂taggedFreeThirdRawDerivative4 (s v) q flip
    simp_rw [mul_one]
    rw [taggedFreeThirdRawDerivative4_test (hs₀ v) q flip hψ]
    simp only [g,ψ,zero_sub,neg_neg]

end PAM4D
