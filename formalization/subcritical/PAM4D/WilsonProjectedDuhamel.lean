import PAM4D.WilsonZeroMassProjection
import PAM4D.WilsonPhysicalWeightedDuhamel

/-!
# Moving-radius Duhamel after exact diagonal projection
-/

open Function MeasureTheory Set
open scoped Classical ContinuousMap Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}
local notation "T" => PAMTorus L
local notation "V" => (Fin n → T)
local notation "Z" => (Fin (n + 1) → T)

private theorem compactRelativeSmoothing4_continuous_for_projection {s : ℝ} (hs : 0 < s)
    {f : V → ℂ} (hf : Continuous f) : Continuous (compactRelativeSmoothing4 L s f) := by
  let F : C(V, ℂ) := ⟨f, hf⟩
  have hTransport : wilsonExteriorHeatTransport s (wilsonRelativeLift f) =
      wilsonRelativeLift (compactRelativeSmoothing4 L s f) :=
    wilsonExteriorHeatTransport_relativeLift hs hf.measurable F.norm_coe_le_norm
  have hFull : Continuous (wilsonRelativeLift (compactRelativeSmoothing4 L s f)) :=
    hTransport ▸ wilsonExteriorHeatTransport_continuous hs (wilsonRelativeLift_continuous hf)
  let Q (z : V) := wilsonRelativeLift (compactRelativeSmoothing4 L s f) (Fin.cons 0 z)
  have hQ : Continuous Q := hFull.comp (wilsonRelativeAnchor_continuous (L := L) (n := n))
  have hEq : Q = compactRelativeSmoothing4 L s f := funext (wilsonRelativeLift_cons_zero _)
  exact hEq ▸ hQ

set_option maxHeartbeats 850000 in
theorem wilsonProjectedExterior_duhamel {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (f₀ f₁ : V → ℂ) (d : ℝ → V → ℂ) (hf₀ : Continuous f₀)
    (hd : ∀ v ∈ Ioo 0 t, Continuous (d v)) :
    let r := wilsonLogRadius ε
    let θ (v : ℝ) := δ * r v ^ 2
    let a (v : ℝ) := δ * (r t ^ 2 - r v ^ 2)
    let Y (v : ℝ) := wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (d v))
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Ioo 0 t, ∀ z, ‖Y v z‖ ≤ C) →
    (∀ z, wilsonRelativeLift f₁ z = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀) z +
      ∫ v in Ioo 0 t, Y v z) →
    let g₀ := wilsonRelativeZeroMass (θ 0) f₀
    let g₁ := wilsonRelativeZeroMass (θ t) f₁
    let g (v : ℝ) := wilsonRelativeZeroMass (θ v) (d v)
    let Y' (v : ℝ) := wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (g v))
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator (uncurry Y')) ∧
    ∀ z, wilsonRelativeLift g₁ z = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift g₀) z +
      ∫ v in Ioo 0 t, Y' v z := by
  intro r θ a Y hYM hYB hEq g₀ g₁ g Y'
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  have ha (v : ℝ) (hv : v < t) : 0 < a v :=
    mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv)
      (wilsonLogRadius_pos hε v).le (show 2 ≠ 0 by decide)))
  have hAdd (v : ℝ) : a v + θ v = θ t := by dsimp [a, θ]; ring
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Measure.restrict_apply, Real.volume_Ioo]⟩
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ univ
  let Ycut := U.indicator (uncurry Y)
  let Yrel (v : ℝ) (z : V) := Y v (Fin.cons 0 z)
  let YrelCut (q : ℝ × V) := Ycut (q.1, Fin.cons 0 q.2)
  have hAnchorM : Measurable (Fin.cons (α := fun _ : Fin (n + 1) ↦ T) 0) := by
    apply measurable_pi_lambda
    intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa only [Fin.cons_zero] using measurable_const
    · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hYrelM : Measurable YrelCut := hYM.comp (measurable_fst.prodMk (hAnchorM.comp measurable_snd))
  obtain ⟨C, hC, hBound⟩ := hYB
  have hYrelCut_eq {v : ℝ} (hv : v ∈ Ioo 0 t) (z : V) : YrelCut (v,z) = Yrel v z :=
    indicator_of_mem (show (v, Fin.cons 0 z) ∈ U from ⟨hv, mem_univ _⟩) _
  have hYrelCutB (q : ℝ × V) : ‖YrelCut q‖ ≤ C := by
    by_cases hq : q.1 ∈ Ioo 0 t
    · rw [show YrelCut q = Yrel q.1 q.2 from hYrelCut_eq hq q.2]
      exact hBound q.1 hq _
    · dsimp [YrelCut, Ycut]
      rw [indicator_of_not_mem (show (q.1, Fin.cons 0 q.2) ∉ U from fun h ↦ hq h.1), norm_zero]
      exact hC
  have hYrelI : Integrable YrelCut (ν.prod volume) :=
    (integrable_const C).mono' hYrelM.aestronglyMeasurable (.of_forall hYrelCutB)
  have hYrelz (z : V) : Integrable (fun v ↦ YrelCut (v, z)) ν :=
    (integrable_const C).mono'
      (hYrelM.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun v ↦ hYrelCutB (v, z))
  have hTransport (s : ℝ) (hs : 0 < s) {f : V → ℂ} (hf : Continuous f) :
      wilsonExteriorHeatTransport s (wilsonRelativeLift f) =
        wilsonRelativeLift (compactRelativeSmoothing4 L s f) :=
    wilsonExteriorHeatTransport_relativeLift hs hf.measurable (ContinuousMap.norm_coe_le_norm ⟨f, hf⟩)
  have hYS (v : ℝ) (hv : v ∈ Ioo 0 t) : Yrel v = compactRelativeSmoothing4 L (a v) (d v) := by
    funext z
    change wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (d v)) (Fin.cons 0 z) = _
    rw [hTransport _ (ha v hv.2) (hd v hv), wilsonRelativeLift_cons_zero]
  let proj (q : ℝ × V) := wilsonRelativeZeroMass (θ t) (fun z ↦ YrelCut (q.1, z)) q.2
  have hProjM : Measurable proj := by
    have hMass := (hYrelM.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure V))).measurable
    exact hYrelM.sub ((hMass.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp
      ((compactDiagonalProfile4_measurable L (θ t)).comp measurable_snd)))
  have hProjectHeat (v : ℝ) (hv : v < t) {f : V → ℂ} (hf : Continuous f) :
      wilsonRelativeZeroMass (θ t) (compactRelativeSmoothing4 L (a v) f) =
        compactRelativeSmoothing4 L (a v) (wilsonRelativeZeroMass (θ v) f) := by
    simpa only [hAdd v] using wilsonRelativeZeroMass_heatTransport (ha v hv) (hθ v) hf.measurable hf
  have hYPT (v : ℝ) (hv : v ∈ Ioo 0 t) : Y' v = wilsonRelativeLift (fun z ↦ proj (v, z)) := by
    change wilsonExteriorHeatTransport (a v) (wilsonRelativeLift (g v)) = _
    rw [hTransport _ (ha v hv.2) (wilsonRelativeZeroMass_continuous (hθ v) (hd v hv))]
    apply congrArg wilsonRelativeLift
    have hYcEq : (fun z ↦ YrelCut (v, z)) = compactRelativeSmoothing4 L (a v) (d v) :=
      (funext fun z ↦ hYrelCut_eq hv z).trans (hYS v hv)
    change compactRelativeSmoothing4 L (a v) (g v) = wilsonRelativeZeroMass (θ t) (fun z ↦ YrelCut (v, z))
    rw [hYcEq, hProjectHeat v hv.2 (hd v hv)]
  let sectionMap (z : Z) (j : Fin n) := z j.succ - z 0
  have hSect : Measurable sectionMap := measurable_pi_lambda _ fun j ↦
    (measurable_pi_apply j.succ).sub (measurable_pi_apply 0)
  constructor
  · let Q (q : ℝ × Z) := proj (q.1, sectionMap q.2)
    have hComp : Measurable Q :=
      hProjM.comp (measurable_fst.prodMk (hSect.comp measurable_snd))
    have hEq : U.indicator Q = U.indicator (uncurry Y') := by
      funext q
      by_cases hq : q.1 ∈ Ioo 0 t
      · have h : q ∈ U := ⟨hq, mem_univ _⟩
        rw [indicator_of_mem h, indicator_of_mem h]
        exact (congrFun (hYPT q.1 hq) q.2).symm
      · have h : q ∉ U := fun h ↦ hq h.1
        rw [indicator_of_not_mem h, indicator_of_not_mem h]
    exact hEq ▸ hComp.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  · intro z
    let w := sectionMap z
    let F₀ := compactRelativeSmoothing4 L (a 0) f₀
    have hF₀ : Continuous F₀ := compactRelativeSmoothing4_continuous_for_projection (ha 0 ht) hf₀
    have hCut (x : V) : f₁ x = F₀ x + ∫ s, YrelCut (s, x) ∂ν := by
      have h₀ : ((wilsonRelativeLift f₁) (Fin.cons 0 x)) = f₁ x := wilsonRelativeLift_cons_zero f₁ x
      have h₁ : wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift f₀) (Fin.cons 0 x) = F₀ x :=
        (congrFun (hTransport _ (ha 0 ht) hf₀) (Fin.cons 0 x)).trans (wilsonRelativeLift_cons_zero F₀ x)
      have h₂ : (∫ s in Ioo 0 t, Y s (Fin.cons 0 x)) = ∫ s, YrelCut (s, x) ∂ν :=
        setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ (hYrelCut_eq hs x).symm)
      exact h₀.symm.trans ((hEq (Fin.cons 0 x)).trans (congrArg₂ (· + ·) h₁ h₂))
    have hF₀I : Integrable F₀ (volume : Measure V) :=
      hF₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F₀)
    have h : wilsonRelativeZeroMass (θ t) f₁ w = wilsonRelativeZeroMass (θ t) F₀ w + ∫ v, proj (v, w) ∂ν :=
      wilsonRelativeZeroMass_duhamel (n := n) (L := L) ν (θ t) F₀ f₁ (fun v z ↦ YrelCut (v, z))
        hF₀I hYrelI hYrelz hCut w
    have h₀ : wilsonRelativeZeroMass (θ t) F₀ w = wilsonExteriorHeatTransport (a 0) (wilsonRelativeLift g₀) z :=
      (congrFun (hProjectHeat 0 ht hf₀) w).trans
        (congrFun (hTransport _ (ha 0 ht) (wilsonRelativeZeroMass_continuous (hθ 0) hf₀)) z).symm
    have h₁ : (∫ v, proj (v, w) ∂ν) = ∫ v in Ioo 0 t, Y' v z :=
      setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ (congrFun (hYPT v hv) z).symm)
    exact h.trans (congrArg₂ (· + ·) h₀ h₁)

end PAM4D
