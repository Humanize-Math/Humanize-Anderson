import PAM4D.WilsonMovingSourceMeasurable
import PAM4D.WilsonProjectedNormContinuity
import PAM4D.WilsonMeanProjectionSource

/-!
# Time-measurability of the projected source at its own radius
-/

open Function MeasureTheory Set
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 1500000 in
theorem wilsonProjectedEndpointNorm_measurable_family {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin (n + 1) ≃ I) (p : ℕ) {r θ : ℝ → ℝ} (hr : Measurable r) (hθ : Continuous θ)
    (hθ₀ : ∀ v, 0 < θ v) {F : ℝ × (I → T) → ℂ} (hF : Measurable F) :
    Measurable (fun v ↦ wilsonProjectedEndpointNorm e (r v) p (θ v) (fun z ↦ F (v,z))) := by
  let Z := Fin n → T
  let Y := Fin (n + 1) → T
  let emb (z : Z) := (Fin.cons (α := fun _ : Fin (n+1) ↦ T) 0 z) ∘ e.symm
  have hEmb : Measurable emb := by
    have hCons : Measurable (fun z : Z ↦ Fin.cons (α := fun _ : Fin (n+1) ↦ T) 0 z) := by
      apply measurable_pi_lambda
      intro i
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact measurable_const
      · exact measurable_pi_apply _
    exact (measurable_pi_lambda _ fun i ↦ measurable_pi_apply (e.symm i)).comp hCons
  let G (q : ℝ × Z) := F (q.1, emb q.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (hEmb.comp measurable_snd))
  let b (v : ℝ) := ∫ z : Z, G (v,z)
  have hb : Measurable b := hG.stronglyMeasurable.integral_prod_right'.measurable
  let c (q : ℝ × Z) := (compactDiagonalProfile4 L (θ q.1) q.2 : ℂ)
  let eθ (q : ℝ × Z) := (θ q.1, q.2)
  have hE : Continuous eθ := (hθ.comp continuous_fst).prodMk continuous_snd
  have hC₀ : Continuous ((fun q : ℝ × Z ↦ compactDiagonalProfile4 L q.1 q.2) ∘ eθ) :=
    ContinuousOn.comp_continuous (wilsonCompactDiagonalProfile4_joint_continuousOn (L := L) (n := n))
      hE (fun q ↦ ⟨hθ₀ q.1,mem_univ q.2⟩)
  have hC : Continuous c := Complex.continuous_ofReal.comp hC₀
  let D (q : ℝ × Z) := G q - b q.1 * c q
  have hD : Measurable D := hG.sub ((hb.comp measurable_fst).mul hC.measurable)
  let sh (y : Y) (j : Fin n) := y j.succ - y 0
  have hSh : Measurable sh := measurable_pi_lambda _ fun j ↦
    (measurable_pi_apply j.succ).sub (measurable_pi_apply 0)
  let U (q : ℝ × Y) := D (q.1,sh q.2)
  have hU : Measurable U := hD.comp (measurable_fst.prodMk (hSh.comp measurable_snd))
  have hStat (v : ℝ) (a : T) (z : Y) : U (v,fun j ↦ a + z j) = U (v,z) :=
    wilsonRelativeLift_stationary (fun w : Z ↦ D (v,w)) a z
  have hN : Measurable (fun v ↦ endpointAnchoredNorm (r v) p (fun z : Y ↦ U (v,z))) :=
    endpointAnchoredNorm_measurable_family (0 : Fin (n+1)) p hr hU hStat
  change Measurable (fun v ↦ endpointAnchoredNorm (r v) p (fun z : Y ↦ U (v,z)))
  exact hN

theorem wilsonProjectedEndpointNorm_indicator_measurable {I : Type*} [Fintype I] {n : ℕ}
    (e : Fin (n + 1) ≃ I) (p k : ℕ) {r θ : ℝ → ℝ} (hr : Measurable r) (hθ : Continuous θ)
    (hθ₀ : ∀ v, 0 < θ v) {s : Set ℝ} (hs : MeasurableSet s) {F : ℝ → (I → T) → ℂ}
    (hF : Measurable ((s ×ˢ univ).indicator (uncurry F))) :
    Measurable (s.indicator (fun v ↦ aritySpatialScale (r v) k *
      wilsonProjectedEndpointNorm e (r v) p (θ v) (F v))) := by
  let G := (s ×ˢ univ).indicator (uncurry F)
  let g (v : ℝ) := aritySpatialScale (r v) k * wilsonProjectedEndpointNorm e (r v) p (θ v) (fun z ↦ G (v,z))
  have hg : Measurable g := (wilsonSpatialScale_measurable_family k hr).mul
    (wilsonProjectedEndpointNorm_measurable_family e p hr hθ hθ₀ hF)
  have hEq : s.indicator (fun v ↦ aritySpatialScale (r v) k *
      wilsonProjectedEndpointNorm e (r v) p (θ v) (F v)) = s.indicator g := by
    funext v
    by_cases hv : v ∈ s
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      have h : (fun z ↦ G (v,z)) = F v := funext fun z ↦ indicator_of_mem (show (v,z) ∈ s ×ˢ univ from
        ⟨hv,mem_univ _⟩) _
      simp only [g, h]
    · rw [indicator_of_not_mem hv, indicator_of_not_mem hv]
  exact hEq.symm ▸ hg.indicator hs

end PAM4D
