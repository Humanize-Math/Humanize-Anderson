import FixedMass.PhysicalOrdinarySelectedStepChain
import FixedMass.RareOrdinarySelectedAnalysis
import FixedMass.RareOrdinarySelectedContradiction

/-! The selected physical ordinary paths, through their exact
finite-sample operators, rule out a positive rough threshold. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_selectedSchedule_contradiction
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (d : RareRayleighScales)
      {S : ℕ → ℕ} (U₀ : ℕ → ScreeningPotentialSection Ω) (q : ∀ n, Fin (S n) → ScreeningRadius)
      (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ S n)
      (step : ℕ → ∀ n, Fin (S n)) (ω : ∀ n, Ω × (Fin (S n) → UnitTorusCandidate))
      (R R₂ : ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
      (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n)
      (hTalenti : TalentiSharpSobolev4) (h : EuclideanRealL2)
      {κ z c v C : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hz : 0 < z) (hz₁ : z ≤ 1)
      (hc : 0 ≤ c) (hv : 0 ≤ v) (hC : 0 ≤ C)
      {P₀ Q₀ p G : ℝ} (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) (hp : 0 < p) (hp₁ : p < 1) (hG : 1 ≤ G)
      (hLower : ∀ j, P₀*p^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q₀*p^j)
      (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
      (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1))
      (a : ℕ → ℝ) (ha : ∀ j, 0<a j),
      let r (n : ℕ) := (d.L n)⁻¹
      let hr (n : ℕ) := inv_pos.mpr (d.hL₀ n).out
      let l (j n : ℕ) := Real.sqrt (d.τ j n)
      let hl (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
      let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
      let W (j n : ℕ) := (U j n).operator (ω n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) (W 0 n)
      let I (j n : ℕ) := d.centeredInverse hm W j n
      let qStep (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
      let Tₙ (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
        (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n) (W j n))
      let E (j : ℕ) := rareEuclideanHeatAtTime (α*(d.η j)^2)
      (∀ n, d.τ 0 n = (r n)^2) →
      (∀ j n, cut j n ≤ cut 0 n) →
      (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) →
      (∀ j, Tendsto (fun n ↦ (q n (step j n)).radius/r n) atTop (𝓝 (a j))) →
      (∀ j n, physicalScreeningGapAt m hm (hl j n) δ (W j n)) →
      (∀ j f g, Tendsto (fun n ↦ ⟪f,I j n g⟫_ℝ) atTop (𝓝 ⟪f,R j g⟫_ℝ)) →
      (∀ j f g, Tendsto (fun n ↦ ⟪f,(I j n*I j n) g⟫_ℝ) atTop (𝓝 ⟪f,R₂ j g⟫_ℝ)) →
      (∀ j n, 1/(N j n:ℝ) ≤ l j n) →
      (∀ j M', 1 ≤ M' → ∀ᶠ n in atTop,
        (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M',
          (physicalScreeningRoughCell hm hα (hl j n) (U j n) (unitCoarseGridCentre (N j n) i) (ω n))^2)
            ≤ C*(physicalRoughPolyLog (d.η j) M')^4) →
      (∀ j M' : ℕ, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:UnitTorus) ((M':ℝ)*r n),
        physicalScreeningLastJump m hm (U₀ n) (qStep j n) (screeningPrefixView (step j n).isLt (ω n)) x = 0) →
      (∀ k : RareWeakPDETest, ∃ (Cweighted : ℝ) (b : ℕ), 0 ≤ Cweighted ∧
        ∀ (j : ℕ) (w : EuclideanRealL2) (f : Coordinates 4 → ℝ) (D : ℝ) (H : EuclideanRealL2),
        Continuous f → HasCompactSupport f → ⇑w =ᵐ[volume] f → 0 ≤ D →
        (∀ x, (1+‖x‖)^12*‖f x‖ ≤ D) →
        Tendsto (fun n ↦ Tₙ j n k.asLp) atTop (𝓝 H) →
        ‖⟪H,w⟫_ℝ-(∫ x,h x*(E j k.asLp x*E j w x))‖ ≤ Cweighted*(d.η j)^2*((j:ℝ)+1)^b*D) →
      ‖h‖ ≤ Real.sqrt (2*(c*z^2)*v) →
      Real.sqrt (2*c*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq) →
      B*Real.sqrt (2*c*v) < 1 →
      ∀ (x y : ℕ → UnitTorus) (x₀ y₀ : Coordinates 4) (zₙ eₙ : ℕ → ℝ),
      Tendsto (fun n ↦ rareCandidateLift (r n) (x n)) atTop (𝓝 x₀) →
      Tendsto (fun n ↦ rareCandidateLift (r n) (y n)) atTop (𝓝 y₀) →
      Tendsto zₙ atTop (𝓝 z) → Tendsto eₙ atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1-eₙ n)*zₙ n ≤
        physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (V n) (x n) (y n)) → False := by
  obtain ⟨B,hB,hContr⟩ := RareRayleighScales.exists_positiveThreshold_contradiction_on_selected_scales hm hδ hα hM
  refine ⟨B,hB,?_⟩
  intro Ω _ d S U₀ q cut hcut step ω R R₂ N hN hTalenti h κ z c v C hκ hκ₁ hz hz₁ hc hv hC
    P₀ Q₀ p G hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier a ha
    r hr l hl U W V I qStep Tₙ E hFinal hOrder hAdj hStepLim hGap hW hW₂ hGrid hWin hZero
    hApprox hh hSob hBudget x y x₀ y₀ zₙ eₙ hx hy hzₙ he hObs
  let U' (j n : ℕ) : ScreeningPotentialSection Unit := (U j n).reindex (fun _ ↦ ω n) measurable_const
  let t (j n : ℕ) := (q n (step j n)).radius/r n
  have ht (j n : ℕ) : 0 < t j n := div_pos (q n (step j n)).radius_pos (hr n)
  have hRadius (j n : ℕ) : (qStep j n (Fin.last (step j n).val)).radius = r n*t j n := by
    change (q n (step j n)).radius = r n*((q n (step j n)).radius/r n)
    rw [div_eq_mul_inv,mul_left_comm (r n),mul_inv_cancel₀ (hr n).ne',mul_one]
  have hWin' (j : ℕ) (M' : ℝ) (hM' : 1 ≤ M') : ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N j n) 0 (r n) (l j n) M',
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hl j n))) (l j n)
          (effectivePotential (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) (W j n))
          (unitCoarseGridCentre (N j n) i))^2) ≤ C*(physicalRoughPolyLog (d.η j) M')^4 := by
    filter_upwards [hWin j M' hM'] with n hn
    have hCell (z : UnitTorus) := physicalScreeningRoughCell_eq_at_selected_time hm hα (d.hτ₀ j n) (U j n) (ω n) z
    simpa only [hCell] using hn
  obtain ⟨hMon,hStep⟩ := physicalOrdinarySchedule_selected_step_chain hm U₀ q cut hcut step ω hOrder hAdj
  obtain ⟨hRate,hEq⟩ := d.ordinary_tested_equation_of_selected_windows (Ω := Unit) (Ω₀ := Ω) hm hδ hα hα' hC
    U' (fun _ ↦ ()) R R₂ N hN (fun j n ↦ (step j n).val) (fun _ n ↦ U₀ n)
    qStep (fun j n ↦ screeningPrefixView (step j n).isLt (ω n)) t a ht ha hStepLim
    hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier h
    hGap hMon hW hW₂ hGrid hWin' hRadius hStep hZero hApprox
  exact hContr (Ω := fun _ ↦ Unit) d U' (fun _ ↦ ()) (R 0) hTalenti h hκ hκ₁ hz hz₁ hc hv hFinal (hGap 0) (hW 0) hh hSob hBudget
    hRate hEq x y x₀ y₀ zₙ eₙ hx hy hzₙ he hObs

end FixedMass
