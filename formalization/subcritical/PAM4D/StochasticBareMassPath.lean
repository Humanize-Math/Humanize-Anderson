import PAM4D.PhysicalWilsonStochasticCumulant
import PAM4D.UVStochasticBareEntry

/-! Zero-mode mean of the coefficient path for an actual noise sample. -/

open Finset Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The first cumulant is the Bochner mean. -/
theorem uvOrderedCumulant_fin_one (X : Fin 1 → Ω → ℂ) :
    uvOrderedCumulant P X = ∫ ω, X 0 ω ∂P := by
  haveI : Subsingleton (Setoid (Fin 1)) := ⟨fun p q => by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    exact iff_of_true (p.refl _) (q.refl _)⟩
  let p : Setoid (Fin 1) := ⊤
  unfold uvOrderedCumulant
  rw [sum_eq_single p (fun q _ hn => (hn (Subsingleton.elim q p)).elim) (by simp only [mem_univ, not_true_eq_false, false_implies])]
  let b : Quotient p := Quotient.mk p 0
  letI : Unique (Quotient p) := ⟨⟨b⟩, fun q => Quotient.inductionOn q fun i =>
    congrArg (Quotient.mk p) (Subsingleton.elim i (0 : Fin 1))⟩
  letI : Unique (UVDependentBlock p b) :=
    ⟨⟨⟨0, rfl⟩⟩, fun j => Subtype.ext (Subsingleton.elim (j.1) (0 : Fin 1))⟩
  rw [prod_eq_single b]
  rotate_left
  · intro j _ hn
    exact (hn (Subsingleton.elim j b)).elim
  · simp only [mem_univ, not_true_eq_false, false_implies]
  have hWeight : (diagramPartitionWeight p : ℂ) = 1 := by
    simp [diagramPartitionWeight, Nat.card_eq_one_iff_unique, uvPartitionWeight]
  rw [hWeight, one_mul]
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  let v : UVDependentBlock p b := ⟨0,rfl⟩
  change (∏ j : UVDependentBlock p b, X j.1 ω) = X 0 ω
  rw [prod_eq_single v]
  · intro j _ hn
    exact (hn (Subsingleton.elim j v)).elim
  · simp only [mem_univ, not_true_eq_false, false_implies]

variable {L : ℝ} [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)

/-- Expected evaluation of the coefficient on the constant Fourier mode. -/
def stochasticBareMass (m : ℂ) (G Q : ℂ[X]) (M n : ℕ)
    (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : ℂ :=
  ∫ ω, uvAngledTestedVertexPath L hu huRe m G Q M n
    (ContinuousLinearMap.id ℂ _) 1 0 s (A ω) ∂P

/-- Expected evaluation of the quadratic path source on the same mode. -/
def stochasticBareMassSource (m : ℂ) (G Q : ℂ[X]) (M n : ℕ)
    (A : Ω → C(PAMTorus L, ℂ)) (s : ℝ) : ℂ :=
  ∫ ω, uvAngledTestedVertexTangent L hu huRe m G Q M n
    (ContinuousLinearMap.id ℂ _) 1 0 s (A ω) ∂P

theorem stochasticBareMass_hasDerivAt (m : ℂ) {G Q : ℂ[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) {M n : ℕ} (hn : n ≤ M)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (stochasticBareMass (P := P) hu huRe m G Q M n A)
      (stochasticBareMassSource (P := P) hu huRe m G Q M n A s) s := by
  have hD := uvAngledTestedVertexCumulant_hasDerivAt L hu huRe (V := Fin 1)
    (fun _ => m) (G := fun _ => G) (Q := fun _ => Q) (fun _ => hG) (fun _ => hQ)
    (fun _ => M) (fun _ => n) (fun _ => hn) (fun _ => ContinuousLinearMap.id ℂ _)
    (fun _ => 1) (fun _ => 0) A hA hMom hs
  simpa only [Fin.sum_univ_one, uvOrderedCumulant_fin_one, update_self,
    stochasticBareMass, stochasticBareMassSource] using hD

/-- The scaled zero-mode mean satisfies the exact product-rule equation
on the smooth branches of the Wilson clock. -/
theorem stochasticBareMass_wilsonScaled_hasDerivAt (m : ℂ) {G Q : ℂ[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) {M n : ℕ} (hn : n ≤ M)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
    {ε ρ γ t : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ)
    (ht : t < wilsonFullEnd ε ρ γ) (hcorner : t ≠ wilsonShortEnd ε ρ) :
    let s := wilsonHeatTime ε ρ γ t
    let J := wilsonClockJacobian ρ γ s
    let a := stochasticBareMass (P := P) hu huRe m G Q M n A
    let f := stochasticBareMassSource (P := P) hu huRe m G Q M n A
    HasDerivAt (fun v => (wilsonHeatTime ε ρ γ v : ℂ) * a (wilsonHeatTime ε ρ γ v))
      ((J : ℂ) * a s + (s : ℂ) * (J • f s)) t := by
  intro s J a f
  have hD := stochasticBareMass_hasDerivAt (P := P) hu huRe m hG hQ hn A hA hMom
    (wilsonHeatTime_pos hε hγ ht)
  have hClock := wilsonHeatTime_hasDerivAt hε hρ hγ ht hcorner
  exact hClock.ofReal_comp.mul (hasDerivAt_wilsonClock hε hρ hγ ht hcorner hD)

end PAM4D
