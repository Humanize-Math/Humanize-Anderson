import PAM4D.TaggedStochasticTerminal

/-!
# Actual terminal continuation of the retained stochastic trajectory
-/

open Filter Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial Topology

noncomputable section

namespace PAM4D

theorem terminalLeft_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C) (f D : ℝ → E) (endpoint : E)
    (hD : ∀ t ∈ Ico a b, HasDerivAt f (D t) t) (hBound : ∀ t ∈ Ico a b, ‖D t‖ ≤ C)
    (hEnd : Tendsto f (𝓝[<] b) (𝓝 endpoint)) :
    ‖endpoint - f a‖ ≤ C * (b - a) := by
  have hLocal (t : ℝ) (ht : t ∈ Ico a b) : ‖f t - f a‖ ≤ C * (t - a) := by
    have hsub {v : ℝ} (hv : v ∈ Icc a t) : v ∈ Ico a b := ⟨hv.1,hv.2.trans_lt ht.2⟩
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun v hv => (hD v (hsub hv)).continuousAt.continuousWithinAt)
      (fun v hv => (hD v (hsub (Ico_subset_Icc_self hv))).hasDerivWithinAt)
      (fun v hv => hBound v (hsub (Ico_subset_Icc_self hv))) t ⟨ht.1, le_rfl⟩
  have hNorm : Tendsto (fun t => ‖f t - f a‖) (𝓝[<] b) (𝓝 ‖endpoint - f a‖) :=
    (hEnd.sub tendsto_const_nhds).norm
  apply isClosed_Iic.mem_of_tendsto hNorm
  have hAbove : ∀ᶠ t in 𝓝[<] b, a ≤ t := nhdsWithin_le_nhds (Ici_mem_nhds hab)
  have hBelow : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  filter_upwards [hAbove,hBelow] with t ha ht
  exact (hLocal t ⟨ha,ht⟩).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.le _) hC)

variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
variable (L : ℝ) [Fact (0 < L)] {u : ℂ}

/-- Continue the genuine retained stochastic curve to the finite Wilson
endpoint. The derivative budget is stated in terms of the actual heat
path source with its Wilson Jacobian. The terminal value is the actual
operator resolvent and is proved to be the left limit. -/
theorem taggedPhysicalStochasticPath4_wilson_tail_le (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (label : V → Fin 2) (m : V → ℂ) (hm : ∀ i, 0 < (m i * u).re) {G Q : V → ℂ[X]}
    (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i)) (M : ℕ)
    (J f : V → C(PAMTorus L, ℂ)) (hJI : ∀ i, Integrable (J i : PAMTorus L → ℂ))
    (x : V → PAMTorus L) (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) {ε ρ γ start budget : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (hbudget : 0 ≤ budget)
    (hStart : wilsonShortEnd ε ρ < start) (hEnd : start < wilsonFullEnd ε ρ γ) :
    let b := taggedPhysicalStochasticPath4 (P := P) L hu huRe label m G Q M J f hJI x A
    (∀ t ∈ Ico start (wilsonFullEnd ε ρ γ), let s := wilsonHeatTime ε ρ γ t
      ‖wilsonClockJacobian ρ γ s • deriv b s‖ ≤ budget) →
    ‖taggedPhysicalStochasticTerminal4 (P := P) L hu huRe label m hm G Q M J f hJI x A -
      b (wilsonHeatTime ε ρ γ start)‖ ≤ budget * (wilsonFullEnd ε ρ γ - start) := by
  intro b hSource
  let a := wilsonHeatTime ε ρ γ
  let D (t : ℝ) := wilsonClockJacobian ρ γ (a t) • deriv b (a t)
  have hD (t : ℝ) (ht : t ∈ Ico start (wilsonFullEnd ε ρ γ)) :
      HasDerivAt (fun v => b (a v)) (D t) t := by
    have htShort := hStart.trans_le ht.1
    have hs : 0 < a t := (sq_nonneg ρ).trans_lt (wilsonHeatTime_tail_gt hγ htShort ht.2)
    obtain ⟨S,_,_,hSplit⟩ := taggedPhysicalStochasticPath4_hasDerivAt_split (P := P) L hu huRe label m
      hG hQ M J f hJI x A hA hMom hs
    have hClock := wilsonHeatTime_hasDerivAt hε hρ hγ ht.2 htShort.ne'
    have h := hSplit.scomp t hClock
    change HasDerivAt b _ (a t) at hSplit
    dsimp only [D]
    rw [hSplit.deriv]
    exact h
  exact terminalLeft_norm_sub_le hEnd hbudget (fun t => b (a t)) D _ hD hSource
    (taggedPhysicalStochasticPath4_wilson_tendsto_terminal (P := P) L hu huRe label m hm M J f hJI x A hA hMom ε ρ γ hγ)

end PAM4D
