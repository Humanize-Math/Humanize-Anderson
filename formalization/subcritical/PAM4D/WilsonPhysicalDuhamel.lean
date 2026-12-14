import PAM4D.WilsonEndpointCumulantFTC
import PAM4D.WilsonClockFTC
import PAM4D.WilsonThreeChannelDuhamel

/-!
# Exact physical moving-radius Duhamel equality
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "XT" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

theorem wilsonLogRadius_pos {ε : ℝ} (hε : 0 < ε) (v : ℝ) : 0 < wilsonLogRadius ε v :=
  mul_pos hε (Real.exp_pos _)

theorem wilsonLogRadius_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (wilsonLogRadius ε) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hε

def wilsonLogEndpointDensity {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(XT, ℂ)) (v : ℝ) (z : Z) : ℂ :=
  wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n
    (τ := δ * wilsonLogRadius ε v ^ 2) (mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2))
    A (wilsonHeatTime ε ρ γ v, z)

def wilsonLogEndpointSource {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (A : Ω → C(XT, ℂ)) (v : ℝ) (z : Z) : ℂ :=
  wilsonClockJacobian ρ γ (wilsonHeatTime ε ρ γ v) •
    wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n
      (τ := δ * wilsonLogRadius ε v ^ 2) (mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2))
      A (wilsonHeatTime ε ρ γ v, z)

theorem wilsonFrozenTargetEndpointSource_measurable {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {τ : ℝ} (hτ : 0 < τ)
    (A : Ω → C(XT, ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) (ε ρ γ : ℝ) :
    let S : Set (ℝ × Z) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    let D (z : ℝ × Z) := S.indicator (wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hτ A) z
    Measurable (fun z : ℝ × Z ↦
      wilsonClockJacobian ρ γ (wilsonHeatTime ε ρ γ z.1) • D (wilsonHeatTime ε ρ γ z.1, z.2)) := by
  intro S D
  obtain ⟨_, hC, _⟩ :=
    wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hτ A hAM hMom
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  have hDM : Measurable D := by
    have hP : Measurable (S.piecewise (wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hτ A)
      (0 : ℝ × Z → ℂ)) := hC.measurable_piecewise continuousOn_const hS
    simpa only [Set.piecewise_eq_indicator, D] using hP
  have hClock : Measurable (fun q : ℝ × Z ↦ wilsonHeatTime ε ρ γ q.1) :=
    (wilsonHeatTime_measurable ε ρ γ).comp measurable_fst
  exact ((wilsonClockJacobian_measurable ρ γ).comp hClock).smul (hDM.comp (hClock.prodMk measurable_snd))

set_option maxHeartbeats 850000 in
/-- The moving-radius Duhamel equality of the actual smoothed
white-noise trajectory, with the original Wilson clock, exact full
endpoint heat transport, and actual local stochastic tangent. -/
theorem wilsonLogEndpointDensity_duhamel (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure XT) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : XT → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(XT, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (hερ : ε ≤ ρ)
    (ht₀ : 0 < t) (ht : t < wilsonFullEnd ε ρ γ) (root : V) (x : Z) :
    let r := wilsonLogRadius ε
    let F := wilsonLogEndpointDensity (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    F t x = wilsonExteriorHeatTransport (δ * (r t ^ 2 - r 0 ^ 2)) (F 0) x +
      ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ * (r t ^ 2 - r v ^ 2)) (D v) x := by
  intro r F D
  let θ (v : ℝ) := δ * r v ^ 2
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  let Φ := wilsonHeatTime ε ρ γ
  let f (s : ℝ) := wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n (hθ t) A (s, x)
  let d (s : ℝ) := wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ t) A (s, x)
  let j (v : ℝ) := wilsonClockJacobian ρ γ (Φ v)
  obtain ⟨_, hC, hDeriv⟩ :=
    wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn (hθ t) A hAM hMom
  have hd : ContinuousOn d (Ioi 0) :=
    hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs ↦ ⟨hs, mem_univ x⟩)
  have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt f (d s) s := hDeriv s hs x
  have hI := wilsonClock_integral_derivative hε hρ hγ hερ ht₀.le ht f d hd hderiv
  rw [intervalIntegral.integral_of_le ht₀.le, ← restrict_Ioo_eq_restrict_Ioc] at hI
  have hDiff (v : ℝ) : δ * (r t ^ 2 - r v ^ 2) = θ t - θ v := by dsimp [θ]; ring
  have hExtra {v : ℝ} (hv : v < t) : 0 < δ * (r t ^ 2 - r v ^ 2) :=
    mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv)
      (wilsonLogRadius_pos hε v).le (show 2 ≠ 0 by decide)))
  have hPlus (v : ℝ) : δ * (r t ^ 2 - r v ^ 2) + θ v = θ t := by rw [hDiff, sub_add_cancel]
  have hFirst : wilsonExteriorHeatTransport (δ * (r t ^ 2 - r 0 ^ 2)) (F 0) x = f (Φ 0) := by
    change wilsonExteriorHeatTransport (δ * (r t ^ 2 - r 0 ^ 2))
      (fun z ↦ wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n (hθ 0) A (Φ 0, z)) x = _
    simp only [wilsonStochasticEndpointPath_eq_white, f]
    have h := wilsonWhiteEndpointCumulant_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m (hExtra ht₀) (hθ 0) (Φ 0) hG hQ M n root x
    convert h using 2
    exact (hPlus 0).symm
  have hY (v : ℝ) (hv : v ∈ Ioo 0 t) :
      wilsonExteriorHeatTransport (δ * (r t ^ 2 - r v ^ 2)) (D v) x = j v • d (Φ v) := by
    have hCut : 0 < Φ v := wilsonHeatTime_pos hε hγ (hv.2.trans ht)
    let a := δ * (r t ^ 2 - r v ^ 2)
    have ha := hExtra hv.2
    change wilsonExteriorHeatTransport a (fun z ↦ j v •
      wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ v) A (Φ v, z)) x = _
    rw [show (fun z ↦ j v • wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ v) A (Φ v, z)) =
      (fun z ↦ (j v : ℂ) * wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ v) A (Φ v, z)) from rfl,
      wilsonExteriorHeatTransport_const_mul,
      wilsonStochasticEndpointTangent_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
        hu huRe m hG hQ M n hn ha (hθ v) hCut root x]
    change (j v : ℂ) * wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (add_pos ha (hθ v)) A (Φ v, x) =
      (j v : ℂ) * wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ t) A (Φ v, x)
    congr 2
    exact hPlus v
  have hEqI : (∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ * (r t ^ 2 - r v ^ 2)) (D v) x) =
      ∫ v in Ioo 0 t, j v • d (Φ v) :=
    setIntegral_congr_fun measurableSet_Ioo hY
  rw [hFirst, hEqI]
  change f (Φ t) = _
  rw [hI]
  abel

set_option maxHeartbeats 850000 in
/-- The moving-radius source transported to the target heat time is jointly
measurable on the actual Duhamel time interval. -/
theorem wilsonLogEndpointTransportedSource_measurable (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure XT) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : XT → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(XT, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (root : V) :
    let r := wilsonLogRadius ε
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    let Y (q : ℝ × Z) := wilsonExteriorHeatTransport (δ * (r t ^ 2 - r q.1 ^ 2)) (D q.1) q.2
    Measurable ((Ioo 0 t ×ˢ (Set.univ : Set Z)).indicator Y) := by
  intro r D Y
  let θ (v : ℝ) := δ * r v ^ 2
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε v) 2)
  let Φ := wilsonHeatTime ε ρ γ
  let j (v : ℝ) := wilsonClockJacobian ρ γ (Φ v)
  let S : Set (ℝ × Z) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let F (q : ℝ × Z) := j q.1 • S.indicator
    (wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ t) A) (Φ q.1, q.2)
  have hFM : Measurable F :=
    wilsonFrozenTargetEndpointSource_measurable hu huRe m hG hQ M n hn (hθ t) A hAM hMom ε ρ γ
  let U : Set (ℝ × Z) := Ioo 0 t ×ˢ Set.univ
  have hU : MeasurableSet U := measurableSet_Ioo.prod MeasurableSet.univ
  have hEq : U.indicator Y = U.indicator F := by
    funext q
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq, indicator_of_mem hq]
      have hv : q.1 < t := hq.1.2
      have hCut : 0 < Φ q.1 := wilsonHeatTime_pos hε hγ (hv.trans ht)
      have hS : (Φ q.1, q.2) ∈ S := ⟨hCut, mem_univ _⟩
      let a := δ * (r t ^ 2 - r q.1 ^ 2)
      have ha : 0 < a := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv)
        (wilsonLogRadius_pos hε q.1).le (show 2 ≠ 0 by decide)))
      have hAdd : a + θ q.1 = θ t := by dsimp [a, θ]; ring
      change wilsonExteriorHeatTransport a (fun z ↦ j q.1 •
        wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ q.1) A (Φ q.1, z)) q.2 =
        j q.1 • S.indicator (wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ t) A) (Φ q.1, q.2)
      rw [indicator_of_mem hS]
      simp only [Complex.real_smul, wilsonExteriorHeatTransport_const_mul,
        wilsonStochasticEndpointTangent_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
          hu huRe m hG hQ M n hn ha (hθ q.1) hCut root q.2]
      congr 2
    · rw [indicator_of_not_mem hq, indicator_of_not_mem hq]
  change Measurable (U.indicator Y)
  rw [hEq]
  exact hFM.indicator hU

end PAM4D
