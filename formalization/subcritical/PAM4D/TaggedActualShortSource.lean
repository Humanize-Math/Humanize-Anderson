import PAM4D.TaggedActualConnectorIdentification
import PAM4D.TaggedActualHierarchyRegularity
import PAM4D.TaggedProjectedShort
import PAM4D.WilsonLogArityCap

/-! The exact full stochastic Wilson source on the physical short clock. -/

open Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V] [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

set_option maxHeartbeats 1300000 in
theorem taggedActualWilsonShortSource4_eq_complete (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure T) P) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    {B : ℝ} (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
    (ξ : T → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
    (A : Ω → C(T,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
    (m : V → ℂ) {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : ℕ) (n : V → ℕ) (hn : ∀ i, n i ≤ M) {ε ρ γ δ t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδh : δ < 1 / 2) (ht : t < wilsonShortEnd ε ρ) :
    let r := wilsonLogRadius ε t
    let X := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A t
    let H i := taggedMixed22Head4 δ r (m i)
    wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) n
      (ρ := ρ) (γ := γ) hε hδ A t =
      wilsonCompleteConnectorSum (P := P) X H n := by
  intro r X H
  let s := wilsonHeatTime ε ρ γ t
  obtain ⟨hs,hShort⟩ := wilsonHeatTime_short_exact hε hρ (γ := γ) ht
  change s = r^2 at hs
  change s ≤ ρ^2 at hShort
  have hr : 0 < r := wilsonLogRadius_pos hε t
  have hS : 0 < s := hs.symm ▸ sq_pos_of_pos hr
  have hFull : t < wilsonFullEnd ε ρ γ := ht.trans (by unfold wilsonFullEnd; exact lt_add_of_pos_right _ (by positivity))
  have hRadius : wilsonRadius ρ γ s = r := wilsonRadius_heatTime hε hρ hγ hFull
  have hθ : 0 < (1-2*δ)*r^2 := mul_pos (by linarith) (sq_pos_of_pos hr)
  have hW : 0 < ((1:ℂ)*(s:ℂ)-(2*δ*wilsonRadius ρ γ s^2:ℝ)).re := by
    rw [hRadius,hs]
    simp only [one_mul,Complex.sub_re,Complex.ofReal_re]
    rwa [show r^2-2*δ*r^2=(1-2*δ)*r^2 by ring]
  have hτ : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos hr)
  have hH (i : V) : Continuous (H i) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ))
  have hHE (i : V) : compactTorusAngledWilsonConnector L ρ γ δ s 1 (m i) = H i := by
    funext x
    rw [compactTorusAngledWilsonConnector_real_short hS hShort,hs,Real.sqrt_sq hr.le]
  have hReg (i : V) (a b : ℕ) (J : Finset V) :=
    taggedActualWilsonDaughters4_regular hL W hφ hcφ hφM hB ξ hξ hVersion A hA (u := 1) (by simp) (by simp) m hG hQ
      (fun _ => M) n hτ s i a b J
  funext x
  have hD := wilsonLogEndpointSource_eq_split (P := P) (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) n hn
    A hAM hMom x hε hρ hγ hδ hFull ht.ne hW
  have hExact := wilsonCompleteConnectorSum_eq_integral (P := P) X H n (fun i => (hH i).measurable)
    (fun i => by
      obtain ⟨C,hC⟩ := (isCompact_range (hH i).norm).bddAbove
      exact ⟨C,(norm_nonneg (H i 0)).trans (hC (Set.mem_range_self 0)),fun z => hC (Set.mem_range_self z)⟩)
    (fun i j => (hReg i j.1.1 j.1.2 ∅).1.1) (fun i j J => (hReg i j.1.1 j.1.2 J.1).2.1.1)
    (fun i j J => (hReg i j.1.1 j.1.2 (hierarchyRemaining i \ J.1)).2.2.1) x
  dsimp only at hD
  rw [hD,hExact]
  simp only [s] at hHE
  simp_rw [hHE]
  rfl

end PAM4D
