import PAM4D.UVDependentDiagramIntegration

/-! Higher cumulants of linear coordinates on the common white-noise
space, using the existing connected-diagram identity. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem gaussianLinear_uvOrderedCumulant_eq_zero {X Ω : Type*} {V : Type}
    [MeasurableSpace X] [MeasurableSpace Ω] [Fintype V] [LinearOrder V]
    {ν : Measure X} {P : Measure Ω}
    (W : WhiteNoiseLaw ν P) (root : V) (f : V → Lp ℝ 2 ν)
    (hCard : 3 ≤ Fintype.card V) :
    uvOrderedCumulant P (fun v ω ↦ (W.evaluate (f v) ω : ℂ)) = 0 := by
  classical
  have hDiagram := diagramWhiteNoise_chainCumulant_connected (K := V) W root (Finset.univ : Finset V)
    (fun _ ↦ Finset.mem_univ _) (id : V → V) f Finset.univ
  have h := hDiagram.trans (Finset.sum_eq_zero fun pairs hp ↦ by
    let d : DecidablePred (fun a : List (V × V) ↦
        ∀ v, UVReach (diagramWickProjectedEdges (id : V → V) a) root v) :=
      fun _ ↦ Classical.propDecidable _
    obtain ⟨hp',hc⟩ := (@Finset.mem_filter _ _ d _ _).1 hp
    have hMin := diagramConnectedWickMatching_minimum root (id : V → V) hp' hc
    simp only [Finset.card_univ] at hMin
    omega)
  have hSlot (v : V) : (Finset.univ.filter (fun i : V ↦ id i = v)) = {v} := by
    ext i
    simp
  simp_rw [hSlot,Finset.prod_singleton] at h
  have hBlock (p : Setoid V) (b : Quotient p) (ω : Ω) :
      (∏ v : UVDependentBlock p b, W.evaluate (f v.1) ω) =
        ∏ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk p v = b), W.evaluate (f v) ω :=
    (Finset.prod_subtype _ (fun i ↦ by simp) (fun v ↦ W.evaluate (f v) ω)).symm
  unfold uvOrderedCumulant
  rw [← Complex.ofReal_zero,← h]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun ω ↦ by
    change (∏ v : UVDependentBlock p b, (W.evaluate (f v.1) ω : ℂ)) =
      ((∏ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk p v = b), W.evaluate (f v) ω : ℝ) : ℂ)
    rw [← hBlock p b ω]
    push_cast <;> exact Finset.prod_congr (by ext; simp) (fun _ _ ↦ rfl)

end FixedMass
