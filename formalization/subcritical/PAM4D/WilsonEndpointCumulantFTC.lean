import PAM4D.WilsonEndpointPathControl
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differential compatibility of the physical endpoint heat transports
-/

open Function Filter MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "XT" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

def wilsonStochasticEndpointPath {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(XT, ℂ))
    (q : ℝ × Z) : ℂ :=
  uvOrderedCumulant P (fun i ↦ wilsonSampleEndpointPath hu huRe m G Q M n hτ A i q)

def wilsonStochasticEndpointTangent {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(XT, ℂ))
    (q : ℝ × Z) : ℂ :=
  ∑ i, uvOrderedCumulant P
    (update (fun j ↦ wilsonSampleEndpointPath hu huRe m G Q M n hτ A j q) i
      (wilsonSampleEndpointTangent hu huRe m G Q M n hτ A i q))

set_option maxHeartbeats 600000 in
theorem wilsonStochasticEndpointPath_regular {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {τ : ℝ} (hτ : 0 < τ)
    (A : Ω → C(XT, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) :
    let F := wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n hτ A
    let Y := wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hτ A
    ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ) ∧ ContinuousOn Y (Set.Ioi 0 ×ˢ Set.univ) ∧
      ∀ t > 0, ∀ z, HasDerivAt (fun s ↦ F (s, z)) (Y (t, z)) t := by
  intro F Y
  let X := wilsonSampleEndpointPath hu huRe m G Q M n hτ A
  let D := wilsonSampleEndpointTangent hu huRe m G Q M n hτ A
  have hLoc (q : ℝ × Z) (hq : q ∈ Set.Ioi 0 ×ˢ Set.univ) : ContinuousAt F q ∧ ContinuousAt Y q := by
    obtain ⟨ε, hε, B, hPow, hM, hC, hB, hD⟩ :=
      wilsonSampleEndpointControl hu huRe m hG hQ M n hn hτ A hA hMom hq.1
    let U : Set (ℝ × Z) := (Metric.ball q.1 ε ∩ Set.Ioi 0) ×ˢ Set.univ
    have hU : IsOpen U := (Metric.isOpen_ball.inter isOpen_Ioi).prod isOpen_univ
    have hqU : q ∈ U := ⟨⟨Metric.mem_ball_self hε, hq.1⟩, mem_univ _⟩
    have hSub : U ⊆ Set.Ioi 0 ×ˢ (Set.univ : Set Z) := fun _ h ↦ ⟨h.1.2, h.2⟩
    have hCF : ContinuousOn F U := uvOrderedCumulant_continuousOn_of_sample_envelope X hPow
      (fun i ω ↦ ((hC i ω).1).mono hSub) (fun i q ↦ (hM i q).1) (fun i q hq ↦ (hB i q hq.1.1 · |>.1))
    have hCY : ContinuousOn Y U := by
      unfold Y wilsonStochasticEndpointTangent
      apply continuousOn_finset_sum
      intro i _
      let Fᵢ (j : V) (q : ℝ × Z) := update (fun k ↦ X k q) i (D i q) j
      apply uvOrderedCumulant_continuousOn_of_sample_envelope Fᵢ hPow
      · intro j ω
        by_cases h : j = i
        · subst j
          simpa only [Fᵢ, update_self] using ((hC i ω).2).mono hSub
        · simpa only [Fᵢ, update_of_ne h] using ((hC j ω).1).mono hSub
      · intro j q
        by_cases h : j = i
        · subst j
          simpa only [Fᵢ, update_self] using (hM i q).2
        · simpa only [Fᵢ, update_of_ne h] using (hM j q).1
      · intro j q hq ω
        by_cases h : j = i
        · subst j
          simpa only [Fᵢ, update_self] using (hB i q hq.1.1 ω).2
        · simpa only [Fᵢ, update_of_ne h] using (hB j q hq.1.1 ω).1
    exact ⟨hCF.continuousAt (hU.mem_nhds hqU), hCY.continuousAt (hU.mem_nhds hqU)⟩
  refine ⟨fun q hq ↦ (hLoc q hq).1.continuousWithinAt, fun q hq ↦ (hLoc q hq).2.continuousWithinAt, ?_⟩
  intro s hs z
  obtain ⟨ε, hε, B, hPow, hM, hC, hB, hD⟩ :=
    wilsonSampleEndpointControl hu huRe m hG hQ M n hn hτ A hA hMom hs
  let e := min ε s
  have he : 0 < e := lt_min hε hs
  have eh (r : ℝ) (hr : r ∈ Metric.ball s e) : r ∈ Metric.ball s ε ∧ 0 < r := by
    refine ⟨Metric.ball_subset_ball (min_le_left _ _) hr, ?_⟩
    have h := Metric.ball_subset_ball (min_le_right ε s) hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h
    linarith [h.1]
  exact uvOrderedCumulant_hasDerivAt_dominated (fun i r ↦ X i (r, z)) (fun i r ↦ D i (r, z)) he hPow
    (fun i r ↦ (hM i (r, z)).1) (fun i ↦ (hM i (s, z)).2)
    (fun ω r hr i ↦ hB i (r, z) (eh r hr).1 ω) (fun ω r hr i ↦ hD i r z ω (eh r hr).2)

set_option maxHeartbeats 600000 in
/-- Differentiate fixed extra endpoint smoothing. Joint continuity yields
a uniform exterior Haar majorant on a small compact time interval. -/
theorem wilsonExteriorHeatTransport_hasDerivAt {I : Type*} [Fintype I] {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {F Y : ℝ × (I → XT) → ℂ} (hF : ContinuousOn F (Set.Ioi 0 ×ˢ Set.univ))
    (hY : ContinuousOn Y (Set.Ioi 0 ×ˢ Set.univ))
    (hd : ∀ t > 0, ∀ z, HasDerivAt (fun r ↦ F (r, z)) (Y (t, z)) t) (x : I → XT) :
    HasDerivAt (fun t ↦ wilsonExteriorHeatTransport a (fun z ↦ F (t, z)) x)
      (wilsonExteriorHeatTransport a (fun z ↦ Y (s, z)) x) s := by
  let Z₀ := I → XT
  let K (z : Z₀) := wilsonExteriorHeatKernel a x z
  have hK : Continuous K := continuous_finset_prod _ fun j _ ↦ Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous ha).comp (continuous_const.sub (continuous_apply j)))
  have hKC : Continuous (fun q : ℝ × Z₀ ↦ K q.2) := hK.comp continuous_snd
  exact hasDerivAt_integral_of_jointContinuousOn (volume : Measure Z₀)
    (hKC.continuousOn.mul hF) (hKC.continuousOn.mul hY)
    (fun t ht z ↦ (hd t ht z).const_mul (K z)) hs

theorem wilsonStochasticEndpointPath_eq_white {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    (G Q : V → ℂ[X]) (M n : V → ℕ) {τ : ℝ} (hτ : 0 < τ) (A : Ω → C(XT, ℂ))
    (t : ℝ) (z : Z) :
    wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n hτ A (t, z) =
      wilsonWhiteEndpointCumulant (P := P) hu huRe m hτ t G Q M n A z := by
  unfold wilsonStochasticEndpointPath wilsonSampleEndpointPath wilsonWhiteEndpointCumulant
  simp only [wilsonSmoothedVertexEndpoint_eq_arity]

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 600000 in
/-- The derivative of the stochastic trajectory at the target smoothing
time is exactly the same exterior heat transport of its local derivative.
The cutoff clock is still the actual angled heat cutoff, independently of
the two positive exterior smoothing times. -/
theorem wilsonStochasticEndpointTangent_heatTransport (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure XT) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : XT → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(XT, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (root : V) (x : Z) :
    wilsonExteriorHeatTransport a (fun z ↦ wilsonStochasticEndpointTangent (P := P)
      hu huRe m G Q M n hb A (s, z)) x =
      wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (add_pos ha hb) A (s, x) := by
  obtain ⟨hbF, hbY, hbD⟩ :=
    wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hb A hAM hMom
  obtain ⟨_, _, hTarget⟩ :=
    wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn (add_pos ha hb) A hAM hMom
  have hD := wilsonExteriorHeatTransport_hasDerivAt ha hs hbF hbY hbD x
  have hEq : (fun t ↦ wilsonExteriorHeatTransport a
      (fun z ↦ wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n hb A (t, z)) x) =
      fun t ↦ wilsonStochasticEndpointPath (P := P) hu huRe m G Q M n (add_pos ha hb) A (t, x) := by
    funext t
    simp only [wilsonStochasticEndpointPath_eq_white]
    exact wilsonWhiteEndpointCumulant_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hu huRe
      m ha hb t hG hQ M n root x
  rw [hEq] at hD
  exact hD.unique (hTarget s hs x)

end PAM4D
