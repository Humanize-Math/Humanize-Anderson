import PAM4D.TaggedStochasticTerminal
import PAM4D.TaggedStochasticFourier
import PAM4D.TaggedStochasticWard

/-!
# Actual resolvent coefficient entering the tagged Ward identity
-/

open Filter Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (L : ℝ) [Fact (0 < L)] {u : ℂ}

/-- The retained physical Fourier covariance of the actual resolvents. -/
def taggedPhysicalCovarianceFourierTerminal4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) (M : ℕ)
    (k : Fin 2 → Grid 4) (A : Ω → C(PAMTorus L, ℂ)) : TaggedL1Algebra M :=
  taggedPhysicalStochasticTerminal4 (P := P) L hu huRe id m hm G Q M
    (fun i => taggedStochasticCharacter4 L (-k i)) (fun i => taggedStochasticCharacter4 L (-k i))
    (fun i => taggedStochasticCharacter4_integrable L (-k i)) (fun _ => 0) A

/-- The Ward selection of the actual terminal Fourier coefficient is
exactly the sum of the high odd and linear resolvent cumulants. -/
theorem taggedPhysicalCovarianceFourierTerminal4_wardSelection (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) {M N : ℕ}
    (hCut : 2 * N + 2 ≤ M) (k : Fin 2 → Grid 4) (A : Ω → C(PAMTorus L, ℂ)) :
    taggedL1WardSelectionCLM M N hCut (taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M k A) =
      ∑ q : Fin (N + 1), taggedPhysicalStochasticTerminalSlot4 (P := P) L hu huRe m hm G Q M
        (taggedTwoSlotDegreeTuple (taggedWardBidegree hCut q))
        (fun i => taggedStochasticCharacter4 L (-k i)) (fun i => taggedStochasticCharacter4 L (-k i))
        (fun i => taggedStochasticCharacter4_integrable L (-k i)) (fun _ => 0) A := by
  unfold taggedPhysicalCovarianceFourierTerminal4 taggedPhysicalStochasticTerminal4
  have hUniv : @Finset.univ (Fin 2 → Fin (M + 1))
        (@Pi.instFintype (Fin 2) (fun _ => Fin (M + 1)) (Classical.decEq _) (Fin.fintype 2) (fun _ => Fin.fintype _)) =
      @Finset.univ (Fin 2 → Fin (M + 1))
        (@Pi.instFintype (Fin 2) (fun _ => Fin (M + 1)) (instDecidableEqFin 2) (Fin.fintype 2) (fun _ => Fin.fintype _)) := by
    ext n
    simp only [Finset.mem_univ]
  rw [hUniv]
  exact taggedL1WardSelectionCLM_twoSlot_sum hCut (fun n =>
    taggedPhysicalStochasticTerminalSlot4 (P := P) L hu huRe m hm G Q M n
      (fun i => taggedStochasticCharacter4 L (-k i)) (fun i => taggedStochasticCharacter4 L (-k i))
      (fun i => taggedStochasticCharacter4_integrable L (-k i)) (fun _ => 0) A)

/-- At zero frequencies the selected cumulants pair the actual integrated
operator outputs applied to the constant right input. There is no
artificial normalization of the Haar volume in this identity. -/
theorem taggedPhysicalCovarianceFourierTerminal4_wardSelection_zero (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) {M N : ℕ}
    (hCut : 2 * N + 2 ≤ M) (A : Ω → C(PAMTorus L, ℂ)) :
    let b := taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M (fun _ => 0) A
    let W (i : Fin 2) (ω : Ω) := finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
      (C (angledConvolutionResolvent4 L hu huRe (m i) (hm i)))
    taggedL1WardSelectionCLM M N hCut b =
      ∑ q : Fin (N + 1), uvOrderedCumulant P (fun i ω =>
        ∫ y, ((W i ω).coeff (taggedTwoSlotDegreeTuple (taggedWardBidegree hCut q) i : ℕ) (1 : C(PAMTorus L, ℂ))) y) := by
  intro b W
  change taggedL1WardSelectionCLM M N hCut
    (taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M (fun _ => 0) A) = _
  rw [taggedPhysicalCovarianceFourierTerminal4_wardSelection]
  apply Finset.sum_congr rfl
  intro q _
  unfold taggedPhysicalStochasticTerminalSlot4
  apply congrArg (uvOrderedCumulant P)
  funext i ω
  have hOne : taggedStochasticCharacter4 L (-(0 : Grid 4)) = (1 : C(PAMTorus L, ℂ)) := by
    ext y
    simp only [neg_zero, taggedStochasticCharacter4_zero, ContinuousMap.one_apply]
  rw [taggedStochasticCharacter4_convolution_at_zero]
  simp only [taggedStochasticCharacter4_zero, one_mul, hOne, W]

/-- The actual finite Wilson Fourier covariance converges at the endpoint
after applying the exact high-odd and linear Ward selection. -/
theorem taggedPhysicalCovarianceFourier4_wilson_ward_tendsto_terminal (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i * u).re) (G Q : Fin 2 → ℂ[X]) {M N : ℕ}
    (hCut : 2 * N + 2 ≤ M) (k : Fin 2 → Grid 4) (A : Ω → C(PAMTorus L, ℂ))
    (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P)
    (ε ρ γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun t => taggedL1WardSelectionCLM M N hCut
      (taggedPhysicalCovarianceFourier4 (P := P) L hu huRe m G Q M k A (wilsonHeatTime ε ρ γ t)))
      (𝓝[<] (wilsonFullEnd ε ρ γ))
      (𝓝 (taggedL1WardSelectionCLM M N hCut (taggedPhysicalCovarianceFourierTerminal4 (P := P) L hu huRe m hm G Q M k A))) := by
  have h := taggedPhysicalStochasticPath4_wilson_tendsto_terminal (P := P) L hu huRe id m hm (G := G) (Q := Q)
    M (fun i => taggedStochasticCharacter4 L (-k i)) (fun i => taggedStochasticCharacter4 L (-k i))
    (fun i => taggedStochasticCharacter4_integrable L (-k i)) (fun _ => 0) A hA hMom ε ρ γ hγ
  exact (taggedL1WardSelectionCLM M N hCut).continuous.continuousAt.tendsto.comp h

end PAM4D
