import PAM4D.TaggedMatrixRelabel
import PAM4D.TaggedRetainedPhysicalFlow

/-!
# Actual covariance matrix at the two physical rate stages
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)] {u : ℂ} {B : ℝ}
local notation "T" => PAMTorus L

def taggedPairArray4 {E : Type*} (x : Fin 2 → E) (i j : Fin 2) : Fin 2 → E := ![x i,x j]

/-- Matrix of true normalized covariance zero modes, with the original
slot label on each occurrence of a diagonal or off-diagonal system. -/
def taggedProjectedPhysicalMatrix4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ))
    (s : ℝ) (i j : Fin 2) : TaggedL1Algebra M :=
  taggedL1RelabelCLM4 M ![i,j] (taggedProjectedCovariance4 (P := P) hu huRe
    (taggedPairArray4 m i j) (taggedPairArray4 G i j) (taggedPairArray4 Q i j) M A s)

def taggedProjectedPhysicalTerminalMatrix4 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i*u).re) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ))
    (i j : Fin 2) : TaggedL1Algebra M :=
  taggedL1RelabelCLM4 M ![i,j] (taggedProjectedCovarianceTerminal4 (P := P) hu huRe
    (taggedPairArray4 m i j) (fun a => by fin_cases a <;> first | exact hm i | exact hm j)
    (taggedPairArray4 G i j) (taggedPairArray4 Q i j) M A)

/-- The exact derivative in the finite real short equation is retained
in the same matrix labeling as the principal scalar flow. -/
def taggedProjectedPhysicalShortMatrixSource4 (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X])
    (M : ℕ) (A : Ω → C(T,ℂ)) {δ r : ℝ} (hτ : 0 < δ*r^2) (i j : Fin 2) : TaggedL1Algebra M :=
  let X (k : Fin 2) (n : ℕ) (x y : T) (ω : Ω) :=
    wilsonSmoothedVertexEndpoint (u := 1) (by simp) (by simp) (taggedPairArray4 m i j k)
      (taggedPairArray4 G i j k) (taggedPairArray4 Q i j k) M n hτ (r^2) (A ω) x y
  taggedL1RelabelCLM4 M ![i,j] (taggedCovarianceShortMassSource4 (P := P) X M (taggedPairArray4 m i j) δ r)

set_option maxHeartbeats 850000 in
theorem taggedProjectedPhysicalMatrix4_hasDerivAt_short
    (hL : 1 ≤ L) (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hSample : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
    (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (m : Fin 2 → ℂ) {G Q : Fin 2 → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M : ℕ) {ε ρ γ δ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (ht : t < wilsonShortEnd ε ρ) :
    let r := ε * Real.exp t
    let hτ : 0 < δ*r^2 := by dsimp [r]; positivity
    HasDerivAt (fun v => taggedProjectedPhysicalMatrix4 (P := P) (u := 1) (by simp) (by simp) m G Q M A
      (wilsonHeatTime ε ρ γ v)) (taggedProjectedPhysicalShortMatrixSource4 (P := P) m G Q M A hτ) t := by
  intro r hτ
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let C := (taggedL1RelabelCLM4 M ![i,j]).restrictScalars ℝ
  have hD := taggedProjectedCovariance4_hasDerivAt_real_short_mass hL W hφ hcφ hφM hB
    ξ hξ hVersion A hSample hA hMom (taggedPairArray4 m i j) (G := taggedPairArray4 G i j)
    (Q := taggedPairArray4 Q i j)
    (fun k => by fin_cases k <;> first | exact hG i | exact hG j)
    (fun k => by fin_cases k <;> first | exact hQ i | exact hQ j)
    M hε hρ hγ hδ hδh ht
  exact C.hasFDerivAt.comp_hasDerivAt t hD

set_option maxHeartbeats 850000 in
theorem taggedProjectedPhysicalMatrix4_terminal_tail_rate (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i*u).re) {G Q : Fin 2 → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i)) (M : ℕ)
    (A : Ω → C(T,ℂ)) (hA : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    {ε ρ γ δ budget : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ u.re/2) (hBudget : 0 ≤ budget)
    (hSource : ∀ t ∈ Ioo (wilsonShortEnd ε ρ) (wilsonFullEnd ε ρ γ),
      let s := wilsonHeatTime ε ρ γ t
      ∀ hτ : 0 < δ * wilsonRadius ρ γ s ^ 2, ∀ i j,
        ‖taggedProjectedCovarianceSource4 (P := P) hu huRe (taggedPairArray4 m i j)
          (taggedPairArray4 G i j) (taggedPairArray4 Q i j) M hτ ρ γ δ s A‖ ≤ budget) :
    ‖taggedProjectedPhysicalTerminalMatrix4 (P := P) hu huRe m hm G Q M A -
      taggedProjectedPhysicalMatrix4 (P := P) hu huRe m G Q M A (ρ^2)‖ ≤ budget*(2*γ) := by
  have hE : 0 ≤ budget*(2*γ) := by positivity
  refine (pi_norm_le_iff_of_nonneg hE).mpr fun i => (pi_norm_le_iff_of_nonneg hE).mpr fun j => ?_
  have h := taggedProjectedCovariance4_terminal_tail_rate (P := P) hu huRe (taggedPairArray4 m i j)
    (fun k => by fin_cases k <;> first | exact hm i | exact hm j)
    (G := taggedPairArray4 G i j) (Q := taggedPairArray4 Q i j)
    (fun k => by fin_cases k <;> first | exact hG i | exact hG j)
    (fun k => by fin_cases k <;> first | exact hQ i | exact hQ j)
      M A hA hMom hε hρ hγ hδ hSmall hBudget (fun t ht hτ => hSource t ht hτ i j)
  exact (taggedL1RelabelCLM4_sub_le ![i,j] _ _).trans h

omit [IsProbabilityMeasure P] in
theorem taggedProjectedPhysicalTerminalMatrix4_entry01 (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : Fin 2 → ℂ) (hm : ∀ i, 0 < (m i*u).re) (G Q : Fin 2 → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ)) :
    taggedProjectedPhysicalTerminalMatrix4 (P := P) hu huRe m hm G Q M A 0 1 =
      taggedProjectedCovarianceTerminal4 (P := P) hu huRe m hm G Q M A := by
  have hId : (![0,1] : Fin 2 → Fin 2) = id := by funext i; fin_cases i <;> rfl
  have hPair {E : Type} (x : Fin 2 → E) : taggedPairArray4 x 0 1 = x := by
    funext i
    fin_cases i <;> rfl
  unfold taggedProjectedPhysicalTerminalMatrix4
  rw [hId,taggedL1RelabelCLM4_id]
  congr 1 <;> apply hPair

end PAM4D
