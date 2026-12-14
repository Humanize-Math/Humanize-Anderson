import PAM4D.WilsonPhysicalDuhamel

/-!
# Uniform compact-time bound for the transported physical source
-/

open Function MeasureTheory Polynomial Set
open scoped Classical ContinuousMap Polynomial Topology

noncomputable section
namespace PAM4D

theorem wilsonHeatTime_mem_compact_positive {ε ρ γ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ht : t < wilsonFullEnd ε ρ γ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ v ∈ Icc 0 t, wilsonHeatTime ε ρ γ v ∈ Icc a b := by
  let a := min (ε ^ 2) (ρ ^ 2)
  let b := max (ε ^ 2 * Real.exp (2 * t)) (-2 * Real.log ((wilsonFullEnd ε ρ γ - t) / (2 * γ)))
  refine ⟨a, b, lt_min (sq_pos_of_pos hε) (sq_pos_of_pos hρ), ?_⟩
  intro v hv
  by_cases hvρ : v ≤ wilsonShortEnd ε ρ
  · rw [wilsonHeatTime, if_pos hvρ]
    have h₀ : 1 ≤ Real.exp (2 * v) := Real.one_le_exp_iff.mpr (by linarith [hv.1])
    have h₁ : Real.exp (2 * v) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith [hv.2])
    exact ⟨(min_le_left _ _).trans (le_mul_of_one_le_right (sq_nonneg ε) h₀),
      (mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)).trans (le_max_left _ _)⟩
  · have hlo := wilsonHeatTime_tail_gt hγ (lt_of_not_ge hvρ) (hv.2.trans_lt ht)
    refine ⟨(min_le_right _ _).trans hlo.le, ?_⟩
    change wilsonHeatTime ε ρ γ v ≤ b
    rw [wilsonHeatTime, if_neg hvρ]
    have hArg : 0 < (wilsonFullEnd ε ρ γ - t) / (2 * γ) := div_pos (sub_pos.mpr ht) (by positivity)
    have hNum : wilsonFullEnd ε ρ γ - t ≤ wilsonFullEnd ε ρ γ - v := sub_le_sub_left hv.2 _
    have hLog := Real.log_le_log hArg (div_le_div_of_nonneg_right hNum (by positivity : 0 ≤ 2 * γ))
    exact (mul_le_mul_of_nonpos_left hLog (by norm_num : (-2 : ℝ) ≤ 0)).trans (le_max_right _ _)

variable {Ω : Type*} {V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (V × Bool → PAMTorus L)

set_option maxHeartbeats 850000 in
theorem wilsonLogEndpointTransportedSource_eq_target (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : V → ℂ)
    {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M n : V → ℕ) (hn : ∀ i, n i ≤ M i) {ε ρ γ δ t v : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (hv : v < t) (root : V) (z : Z) :
    let r := wilsonLogRadius ε
    let Φ := wilsonHeatTime ε ρ γ
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    let hτ : 0 < δ * r t ^ 2 := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
    wilsonExteriorHeatTransport (δ * (r t ^ 2 - r v ^ 2)) (D v) z =
      wilsonClockJacobian ρ γ (Φ v) •
        wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hτ A (Φ v, z) := by
  intro r Φ D hτ
  let θ (s : ℝ) := δ * r s ^ 2
  let a := δ * (r t ^ 2 - r v ^ 2)
  have hθ (s : ℝ) : 0 < θ s := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε s) 2)
  have hCut : 0 < Φ v := wilsonHeatTime_pos hε hγ (hv.trans ht)
  have ha : 0 < a := mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ (wilsonLogRadius_strictMono hε hv)
    (wilsonLogRadius_pos hε v).le (show 2 ≠ 0 by decide)))
  have hAdd : a + θ v = θ t := by dsimp [a, θ]; ring
  change wilsonExteriorHeatTransport a (fun x ↦ wilsonClockJacobian ρ γ (Φ v) •
    wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n (hθ v) A (Φ v, x)) z = _
  simp only [Complex.real_smul, wilsonExteriorHeatTransport_const_mul,
    wilsonStochasticEndpointTangent_heatTransport hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
      hu huRe m hG hQ M n hn ha (hθ v) hCut root z]
  congr 2

set_option maxHeartbeats 850000 in
/-- The source after physical exterior transport is bounded on every
compact clock interval prior to the terminal propagator. -/
theorem wilsonLogEndpointTransportedSource_bounded (hL : 1 ≤ L)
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
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (ht : t < wilsonFullEnd ε ρ γ) (root : V) :
    let r := wilsonLogRadius ε
    let D := wilsonLogEndpointSource (P := P) hu huRe m G Q M n (ρ := ρ) (γ := γ) hε hδ A
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Ioo 0 t, ∀ z : Z,
      ‖wilsonExteriorHeatTransport (δ * (r t ^ 2 - r v ^ 2)) (D v) z‖ ≤ C := by
  intro r D
  let θ := δ * r t ^ 2
  have hθ : 0 < θ := mul_pos hδ (pow_pos (wilsonLogRadius_pos hε t) 2)
  let U := wilsonStochasticEndpointTangent (P := P) hu huRe m G Q M n hθ A
  obtain ⟨_, hC, _⟩ := wilsonStochasticEndpointPath_regular hu huRe m hG hQ M n hn hθ A hAM hMom
  obtain ⟨a, b, ha, hT⟩ := wilsonHeatTime_mem_compact_positive hε hρ hγ ht
  let S : Set (ℝ × Z) := Icc a b ×ˢ univ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hSub : S ⊆ Ioi 0 ×ˢ univ := fun _ h ↦ ⟨ha.trans_le h.1.1, h.2⟩
  obtain ⟨C, hC⟩ := hS.bddAbove_image (hC.mono hSub).norm
  let J := max (2 * b) (γ⁻¹ * Real.exp (b / 2))
  have hJ : 0 ≤ J := (by positivity : 0 ≤ γ⁻¹ * Real.exp (b / 2)).trans (le_max_right _ _)
  have hJC {s : ℝ} (hs : s ∈ Icc a b) : |wilsonClockJacobian ρ γ s| ≤ J := by
    have hs₀ : 0 < s := ha.trans_le hs.1
    unfold wilsonClockJacobian
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_left _ _)
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.2]))
        (by positivity : 0 ≤ γ⁻¹)).trans (le_max_right _ _)
  refine ⟨J * max C 0, mul_nonneg hJ (le_max_right _ _), ?_⟩
  intro v hv z
  rw [wilsonLogEndpointTransportedSource_eq_target hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
    hu huRe m hG hQ M n hn hε hγ hδ ht hv.2 root z, norm_smul, Real.norm_eq_abs]
  have hvT := hT v ⟨hv.1.le, hv.2.le⟩
  have hU : ‖U (wilsonHeatTime ε ρ γ v, z)‖ ≤ C := hC (mem_image_of_mem _ ⟨hvT, mem_univ z⟩)
  exact mul_le_mul (hJC hvT) (hU.trans (le_max_left _ _)) (norm_nonneg _) hJ

end PAM4D
