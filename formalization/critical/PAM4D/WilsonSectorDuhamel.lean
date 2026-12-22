import PAM4D.WilsonSectorDensity
import PAM4D.WilsonSectorEndpointRegularity
import PAM4D.WilsonSectorClockFTC
import PAM4D.WilsonCumulantExteriorHeat

/-!
# Exact physical moving-radius Duhamel equation for mixed-sector slots
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → T)

theorem wilsonSectorStochasticEndpointPath_heatTransport
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (G Q : V → ℂ[X]) (M n : V → ℕ) (hn : ∀ i, n i ≤ M i)
    (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) (s : ℝ) (x : Z) :
    wilsonExteriorHeatTransport a (fun z ↦ wilsonSectorStochasticEndpointPath (P := P)
      u m hu huRe G Q M n hb A (s,z)) x =
      wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n (add_pos ha hb) A (s,x) :=
  wilsonEndpointCumulantOnGreen_heatTransport ha hb
    (fun i ↦ angledConvolutionPath4 L (hu i) (huRe i) (m i)) G Q M n hn A hAM hMom s x

theorem wilsonSectorStochasticEndpointTangent_heatTransport
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) {s : ℝ} (hs : 0 < s) (x : Z) :
    wilsonExteriorHeatTransport a (fun z ↦ wilsonSectorStochasticEndpointTangent (P := P)
      u m hu huRe G Q M n hb A (s,z)) x =
      wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (add_pos ha hb) A (s,x) := by
  obtain ⟨hF,hY,hD⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn hb A hAM hMom
  obtain ⟨_,_,hD'⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn (add_pos ha hb) A hAM hMom
  have h := wilsonExteriorHeatTransport_hasDerivAt ha hs hF hY hD x
  have hEq : (fun r ↦ wilsonExteriorHeatTransport a
      (fun z ↦ wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n hb A (r,z)) x) =
      fun r ↦ wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n (add_pos ha hb) A (r,x) :=
    funext fun r ↦ wilsonSectorStochasticEndpointPath_heatTransport u m hu huRe ha hb G Q M n hn A hAM hMom r x
  rw [hEq] at h
  exact h.unique (hD' s hs x)

def wilsonSectorLogEndpointSource (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ) (G Q : V → ℂ[X]) (M n : V → ℕ)
    (A : Ω → C(T,ℂ)) (t : ℝ) (z : Z) : ℂ :=
  let s := wilsonSectorHeatTime ε ρ γ a t
  wilsonSectorJacobian ρ γ a s •
    wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n
      (mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))) A (s,z)

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointDensity_duhamel
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    {ε ρ γ a δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a)
    (hδ : 0 < δ) (hερ : ε ≤ ρ) (ht₀ : 0 < t) (ht : t < wilsonSectorFullEnd ε ρ γ a) (x : Z) :
    let r := wilsonLogRadius ε
    let F := wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a G Q M n A
    let D := wilsonSectorLogEndpointSource (P := P) u m hu huRe hε hδ ρ γ a G Q M n A
    F t x = wilsonExteriorHeatTransport (δ*(r t^2-r 0^2)) (F 0) x +
      ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (D v) x := by
  intro r F D
  let θ (v : ℝ) := δ*r v^2
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
  let Φ := wilsonSectorHeatTime ε ρ γ a
  let f (s : ℝ) := wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n (hθ t) A (s,x)
  let d (s : ℝ) := wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (hθ t) A (s,x)
  let j (v : ℝ) := wilsonSectorJacobian ρ γ a (Φ v)
  have hF (v : ℝ) (hv : v < wilsonSectorFullEnd ε ρ γ a) :
      F v = fun z ↦ wilsonSectorStochasticEndpointPath (P := P) u m hu huRe G Q M n (hθ v) A (Φ v,z) := by
    unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
      wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
    simp only [wilsonSectorClosedGreen,if_pos hv,θ,r,Φ]
  obtain ⟨_,hC,hDeriv⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn (hθ t) A hAM hMom
  have hd : ContinuousOn d (Ioi 0) :=
    hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs ↦ ⟨hs,mem_univ x⟩)
  have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt f (d s) s := hDeriv s hs x
  have hI := wilsonSectorClock_integral_derivative hε hρ hγ ha hερ ht₀.le ht f d hd hderiv
  rw [intervalIntegral.integral_of_le ht₀.le,← restrict_Ioo_eq_restrict_Ioc] at hI
  have hDiff (v : ℝ) : δ*(r t^2-r v^2) = θ t - θ v := by dsimp [θ]; ring
  have hExtra {v : ℝ} (hv : v < t) : 0 < δ*(r t^2-r v^2) :=
    mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv)
      (wilsonLogRadius_pos hε v).le (show 2 ≠ 0 by decide)))
  have hPlus (v : ℝ) : δ*(r t^2-r v^2) + θ v = θ t := by rw [hDiff,sub_add_cancel]
  have hFirst : wilsonExteriorHeatTransport (δ*(r t^2-r 0^2)) (F 0) x = f (Φ 0) := by
    rw [hF 0 (ht₀.trans ht)]
    have h := wilsonSectorStochasticEndpointPath_heatTransport u m hu huRe
      (hExtra ht₀) (hθ 0) G Q M n hn A hAM hMom (Φ 0) x
    convert h using 2
    exact (hPlus 0).symm
  have hY (v : ℝ) (hv : v ∈ Ioo 0 t) :
      wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (D v) x = j v • d (Φ v) := by
    have hCut : 0 < Φ v := wilsonSectorHeatTime_pos hε hγ ha (hv.2.trans ht)
    let e := δ*(r t^2-r v^2)
    have he := hExtra hv.2
    change wilsonExteriorHeatTransport e
      (fun z ↦ (j v : ℂ) * wilsonSectorStochasticEndpointTangent (P := P)
        u m hu huRe G Q M n (hθ v) A (Φ v,z)) x = _
    rw [wilsonExteriorHeatTransport_const_mul,wilsonSectorStochasticEndpointTangent_heatTransport
      u m hu huRe he (hθ v) hG hQ M n hn A hAM hMom hCut x]
    change (j v : ℂ) * wilsonSectorStochasticEndpointTangent (P := P)
        u m hu huRe G Q M n (add_pos he (hθ v)) A (Φ v,x) =
      (j v : ℂ) * wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (hθ t) A (Φ v,x)
    congr 2
    exact hPlus v
  have hEqI : (∫ v in Ioo 0 t, wilsonExteriorHeatTransport (δ*(r t^2-r v^2)) (D v) x) =
      ∫ v in Ioo 0 t, j v • d (Φ v) := setIntegral_congr_fun measurableSet_Ioo hY
  rw [hFirst,hEqI,hF t ht]
  change f (Φ t) = _
  rw [hI]
  abel

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogEndpointTransportedSource_measurable
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P)
    {ε ρ γ a δ t : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (ha : 0 < a) (hδ : 0 < δ)
    (ht : t < wilsonSectorFullEnd ε ρ γ a) :
    let r := wilsonLogRadius ε
    let D := wilsonSectorLogEndpointSource (P := P) u m hu huRe hε hδ ρ γ a G Q M n A
    let Y (q : ℝ × Z) := wilsonExteriorHeatTransport (δ*(r t^2-r q.1^2)) (D q.1) q.2
    Measurable ((Ioo 0 t ×ˢ (univ : Set Z)).indicator Y) := by
  intro r D Y
  let θ (v : ℝ) := δ*r v^2
  have hθ (v : ℝ) : 0 < θ v := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε v))
  let Φ := wilsonSectorHeatTime ε ρ γ a
  let j (v : ℝ) := wilsonSectorJacobian ρ γ a (Φ v)
  let S : Set (ℝ × Z) := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Z)
  let E := wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (hθ t) A
  let F (q : ℝ × Z) := j q.1 • S.indicator E (Φ q.1,q.2)
  obtain ⟨_,hC,_⟩ := wilsonSectorStochasticEndpointPath_regular u m hu huRe hG hQ M n hn (hθ t) A hAM hMom
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  have hE : Measurable (S.indicator E) := by
    have hP : Measurable (S.piecewise E (0 : ℝ × Z → ℂ)) :=
      hC.measurable_piecewise continuousOn_const hS
    simpa only [Set.piecewise_eq_indicator] using hP
  have hΦ : Measurable (fun q : ℝ × Z ↦ Φ q.1) :=
    (wilsonSectorHeatTime_measurable ε ρ γ a).comp measurable_fst
  have hj : Measurable (fun q : ℝ × Z ↦ j q.1) :=
    (wilsonSectorJacobian_measurable ρ γ a).comp hΦ
  have hF : Measurable F := hj.smul (hE.comp (hΦ.prodMk measurable_snd))
  let U : Set (ℝ × Z) := Set.Ioo 0 t ×ˢ (Set.univ : Set Z)
  have hU : MeasurableSet U := measurableSet_Ioo.prod MeasurableSet.univ
  have hEq : U.indicator Y = U.indicator F := by
    funext q
    by_cases hq : q ∈ U
    · rw [indicator_of_mem hq,indicator_of_mem hq]
      have hv : q.1 < t := hq.1.2
      have hCut : 0 < Φ q.1 := wilsonSectorHeatTime_pos hε hγ ha (hv.trans ht)
      have hs : (Φ q.1,q.2) ∈ S := ⟨hCut,mem_univ _⟩
      let e := δ*(r t^2-r q.1^2)
      have he : 0 < e := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv)
        (wilsonLogRadius_pos hε q.1).le (show 2 ≠ 0 by decide)))
      have hAdd : e + θ q.1 = θ t := by dsimp [e,θ]; ring
      change wilsonExteriorHeatTransport e (fun z ↦ j q.1 •
        wilsonSectorStochasticEndpointTangent (P := P) u m hu huRe G Q M n (hθ q.1) A (Φ q.1,z)) q.2 =
        j q.1 • S.indicator E (Φ q.1,q.2)
      rw [indicator_of_mem hs]
      simp only [Complex.real_smul,wilsonExteriorHeatTransport_const_mul,
        wilsonSectorStochasticEndpointTangent_heatTransport u m hu huRe he (hθ q.1) hG hQ M n hn A hAM hMom hCut q.2]
      congr 2
    · rw [indicator_of_not_mem hq,indicator_of_not_mem hq]
  change Measurable (U.indicator Y)
  rw [hEq]
  exact hF.indicator hU

end PAM4D
