import PAM4D.WilsonJointHeat
import PAM4D.WilsonPhysicalDuhamel

/-!
# Continuity of the actual smoothed trajectory on compact Wilson intervals
-/

open Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

theorem wilsonHeatTime_continuousOn_compact {ε ρ γ T : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ)
    (hT : T < wilsonFullEnd ε ρ γ) : ContinuousOn (wilsonHeatTime ε ρ γ) (Icc 0 T) := by
  let c := wilsonShortEnd ε ρ
  let S := Icc 0 T ∩ Iic c
  let U := Icc 0 T ∩ Ici c
  let a (v : ℝ) := ε ^ 2 * Real.exp (2 * v)
  let b (v : ℝ) := -2 * Real.log ((wilsonFullEnd ε ρ γ - v) / (2 * γ))
  have ha : Continuous a := by dsimp [a]; fun_prop
  have haEq {v : ℝ} (hv : v ≤ c) : wilsonHeatTime ε ρ γ v = a v := if_pos hv
  have hbEq {v : ℝ} (hv : c ≤ v) : wilsonHeatTime ε ρ γ v = b v := by
    rcases eq_or_lt_of_le hv with hv | hv
    · subst v
      have hA : a c = ρ ^ 2 := by
        dsimp only [a,c]
        rw [show ε ^ 2 * Real.exp (2 * wilsonShortEnd ε ρ) = (ε * Real.exp (wilsonShortEnd ε ρ)) ^ 2 by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num,
          wilsonShortEnd, Real.exp_log (div_pos hρ hε), mul_div_cancel₀ _ hε.ne']
      have hB : b c = ρ ^ 2 := by
        dsimp only [b,c,wilsonFullEnd]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity : 2 * γ ≠ 0), Real.log_exp]
        ring
      exact (haEq le_rfl).trans (hA.trans hB.symm)
    · exact if_neg (not_le_of_gt hv)
  have hB : ContinuousOn b U := by
    have h₀ : Continuous (fun v : ℝ ↦ (wilsonFullEnd ε ρ γ - v) / (2 * γ)) := by fun_prop
    have hLog : ContinuousOn (fun v : ℝ ↦ Real.log ((wilsonFullEnd ε ρ γ - v) / (2 * γ))) U :=
      h₀.continuousOn.log (fun v hv ↦ (div_pos (sub_pos.mpr (hv.1.2.trans_lt hT)) (by positivity)).ne')
    exact continuousOn_const.mul hLog
  have hU₀ : IsClosed S := isClosed_Icc.inter isClosed_Iic
  have hU₁ : IsClosed U := isClosed_Icc.inter isClosed_Ici
  have hS : ContinuousOn (wilsonHeatTime ε ρ γ) S := ha.continuousOn.congr (fun _ hv ↦ haEq hv.2)
  have hU : ContinuousOn (wilsonHeatTime ε ρ γ) U := hB.congr (fun _ hv ↦ hbEq hv.2)
  exact (hS.union_isClosed hU₀ hU₁ hU).mono (fun v hv ↦
    (le_total v c).elim (fun h ↦ Or.inl ⟨hv,h⟩) (fun h ↦ Or.inr ⟨hv,h⟩))

theorem continuousOn_parametric_integral_compact {S T E : Type*} [TopologicalSpace S]
    [MeasurableSpace T] [TopologicalSpace T] [BorelSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure T) [IsFiniteMeasure μ] {U : Set S} {F : S × T → E}
    (hF : ContinuousOn F (U ×ˢ univ)) : ContinuousOn (fun s ↦ ∫ z, F (s,z) ∂μ) U := by
  rw [continuousOn_iff_continuous_restrict]
  have hC : Continuous (fun q : U × T ↦ F ((q.1 : S), q.2)) :=
    ContinuousOn.comp_continuous hF
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun q ↦ ⟨q.1.property, mem_univ _⟩)
  have hInt (f : C(T,E)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Λ : C(T,E) →ₗ[ℝ] E :=
    { toFun := fun f ↦ ∫ z, f z ∂μ
      map_add' := fun f g ↦ integral_add (hInt f) (hInt g)
      map_smul' := fun c f ↦ integral_smul c f }
  have hK (f : C(T,E)) : ‖Λ f‖ ≤ μ.real univ * ‖f‖ := by
    have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) ‖f‖) (.of_forall f.norm_coe_le_norm)
    simpa only [Λ, LinearMap.coe_mk, AddHom.coe_mk, integral_const, smul_eq_mul] using h
  let K := Λ.mkContinuous (μ.real univ) hK
  let f (s : U) : C(T,E) := ⟨fun z ↦ F ((s : S),z), hC.comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f hC
  exact K.continuous.comp hf

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 850000 in
theorem wilsonExteriorHeatTransport_continuousOn_family {S I : Type*} [TopologicalSpace S] [Fintype I]
    {U : Set S} {a : S → ℝ} (ha : ContinuousOn a U) (ha₀ : ∀ s ∈ U, 0 < a s)
    {F : S × (I → T) → ℂ} (hF : ContinuousOn F (U ×ˢ univ)) :
    ContinuousOn (fun q : S × (I → T) ↦ wilsonExteriorHeatTransport (a q.1) (fun z ↦ F (q.1,z)) q.2)
      (U ×ˢ univ) := by
  let Z := I → T
  let U₀ : Set (S × Z) := U ×ˢ univ
  let U₁ : Set ((S × Z) × Z) := U₀ ×ˢ univ
  have hTime : ContinuousOn (fun q : (S × Z) × Z ↦ a q.1.1) U₁ :=
    ha.comp (continuous_fst.comp continuous_fst).continuousOn (fun _ h ↦ h.1.1)
  have hShift (i : I) : Continuous (fun q : (S × Z) × Z ↦ q.1.2 i - q.2 i) :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub ((continuous_apply i).comp continuous_snd)
  have hC (i : I) : ContinuousOn (fun q : (S × Z) × Z ↦
      (compactTorusHeat4 L (a q.1.1) (q.1.2 i - q.2 i) : ℂ)) U₁ := by
    have h := (wilsonCompactTorusHeat4_joint_continuousOn (L := L)).comp
      (hTime.prodMk (hShift i).continuousOn) (fun q hq ↦ ⟨ha₀ q.1.1 hq.1.1, mem_univ _⟩)
    exact Complex.continuous_ofReal.comp_continuousOn h
  have hF' : ContinuousOn (fun q : (S × Z) × Z ↦ F (q.1.1,q.2)) U₁ :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q h ↦ ⟨h.1.1, mem_univ q.2⟩)
  let G (q : (S × Z) × Z) := wilsonExteriorHeatKernel (a q.1.1) q.1.2 q.2 * F (q.1.1,q.2)
  have hG : ContinuousOn G U₁ := (continuousOn_finset_prod _ (fun i _ ↦ hC i)).mul hF'
  change ContinuousOn (fun q : S × Z ↦ ∫ z : Z, G (q,z)) U₀
  exact continuousOn_parametric_integral_compact volume hG

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
local notation "Z" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointDensity_continuousOn_compact (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (ht : t < wilsonFullEnd ε ρ γ) (root : V) :
    let F := wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    ContinuousOn (uncurry F) (Icc 0 t ×ˢ (univ : Set Z)) := by
  intro F
  let r := wilsonLogRadius ε
  let Φ := wilsonHeatTime ε ρ γ
  let b := δ * ε ^ 2 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let a (v : ℝ) := δ * r v ^ 2 - b
  have hrC : Continuous r := continuous_const.mul Real.continuous_exp
  have ha : Continuous a := (continuous_const.mul (hrC.pow 2)).sub continuous_const
  have ha₀ (v : ℝ) (hv : v ∈ Icc 0 t) : 0 < a v := by
    have hrv : ε ≤ r v := le_mul_of_one_le_right hε.le (Real.one_le_exp_iff.mpr hv.1)
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hrv 2) hδ.le
    dsimp only [a,b]
    linarith only [h, show 0 < δ * ε ^ 2 by positivity]
  have hΦ : ContinuousOn Φ (Icc 0 t) := wilsonHeatTime_continuousOn_compact hε hρ hγ ht
  let F₀ (q : ℝ × Z) := wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n hb A (Φ q.1,q.2)
  obtain ⟨hFC, _, _⟩ := wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hb A hAM hMom
  have hF₀ : ContinuousOn F₀ (Icc 0 t ×ˢ univ) := hFC.comp
    (((hΦ.comp continuous_fst.continuousOn (fun _ q ↦ q.1))).prodMk continuous_snd.continuousOn)
    (fun q hq ↦ ⟨wilsonHeatTime_pos hε hγ (hq.1.2.trans_lt ht), hq.2⟩)
  let Y (q : ℝ × Z) := wilsonExteriorHeatTransport (a q.1) (fun z ↦ F₀ (q.1,z)) q.2
  have hY : ContinuousOn Y (Icc 0 t ×ˢ univ) :=
    wilsonExteriorHeatTransport_continuousOn_family ha.continuousOn ha₀ hF₀
  apply hY.congr
  intro q hq
  have hAdd : a q.1 + b = δ * r q.1 ^ 2 := sub_add_cancel _ _
  have h := wilsonWhiteEndpointCumulant_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe m
    (ha₀ q.1 hq.1) hb (Φ q.1) hG hQ M n root q.2
  change wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A q.1 q.2 = Y q
  dsimp only [Y, F₀, wilsonLogEndpointDensity]
  simp only [wilsonStochasticEndpointPath_eq_white]
  convert h.symm using 2
  exact hAdd.symm

end PAM4D
