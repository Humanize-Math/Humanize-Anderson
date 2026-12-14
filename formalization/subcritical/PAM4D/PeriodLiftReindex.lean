import PAM4D.PeriodLiftTimeExpansion
import PAM4D.BridgeFourierElement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The two endpoints occupy the spatial eight coordinates. The
measurable equivalences preserve physical Lebesgue and cell measures. -/

open Function MeasureTheory Set
open scoped BigOperators ENNReal SchwartzMap

noncomputable section

namespace PAM4D

def periodLiftEndpointJoin (X : Type*) [MeasurableSpace X] :
    ((Fin 4 → X) × (Fin 4 → X)) ≃ᵐ (Fin 8 → X) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => X) finSumFinEquiv)

theorem periodLiftEndpointJoin_measurePreserving (X : Type*) [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (periodLiftEndpointJoin X) := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin 8 => X) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 4 ⊕ Fin 4 => X))

@[simp] theorem periodLiftEndpointJoin_castAdd (X : Type*) [MeasurableSpace X]
    (p : (Fin 4 → X) × (Fin 4 → X)) (i : Fin 4) :
    periodLiftEndpointJoin X p (Fin.castAdd 4 i) = p.1 i := by
  rw [← finSumFinEquiv_apply_left]
  unfold periodLiftEndpointJoin
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem periodLiftEndpointJoin_natAdd (X : Type*) [MeasurableSpace X]
    (p : (Fin 4 → X) × (Fin 4 → X)) (i : Fin 4) :
    periodLiftEndpointJoin X p (Fin.natAdd 4 i) = p.2 i := by
  rw [← finSumFinEquiv_apply_right]
  unfold periodLiftEndpointJoin
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem periodLiftEndpointJoin_symm_fst (X : Type*) [MeasurableSpace X]
    (u : Fin 8 → X) (i : Fin 4) :
    ((periodLiftEndpointJoin X).symm u).1 i = u (Fin.castAdd 4 i) := by
  conv_rhs => rw [← (periodLiftEndpointJoin X).apply_symm_apply u]
  exact (periodLiftEndpointJoin_castAdd X _ _).symm

theorem periodLiftEndpointJoin_symm_snd (X : Type*) [MeasurableSpace X]
    (u : Fin 8 → X) (i : Fin 4) :
    ((periodLiftEndpointJoin X).symm u).2 i = u (Fin.natAdd 4 i) := by
  conv_rhs => rw [← (periodLiftEndpointJoin X).apply_symm_apply u]
  exact (periodLiftEndpointJoin_natAdd X _ _).symm

theorem periodLiftEndpointJoin_mem_cell {L : ℝ} (hL : 0 < L)
    (p : Coordinates 4 × Coordinates 4) :
    periodLiftEndpointJoin ℝ p ∈ periodCell L ↔ p.1 ∈ periodCell L ∧ p.2 ∈ periodCell L := by
  simp only [periodCell_eq_pi hL, mem_univ_pi]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [periodLiftEndpointJoin_castAdd] using h (Fin.castAdd 4 i),
      fun i => by simpa only [periodLiftEndpointJoin_natAdd] using h (Fin.natAdd 4 i)⟩
  · rintro ⟨h₁,h₂⟩ i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).surjective i
    cases j with
    | inl j => simpa only [finSumFinEquiv_apply_left, periodLiftEndpointJoin_castAdd] using h₁ j
    | inr j => simpa only [finSumFinEquiv_apply_right, periodLiftEndpointJoin_natAdd] using h₂ j

theorem periodLiftEndpointJoin_measurePreserving_cell {L : ℝ} (hL : 0 < L) :
    MeasurePreserving (periodLiftEndpointJoin ℝ)
      ((periodLiftCellMeasure (n := 4) L).prod (periodLiftCellMeasure (n := 4) L))
      (periodLiftCellMeasure (n := 8) L) := by
  have hp := periodLiftEndpointJoin_measurePreserving ℝ
  have he : (periodLiftEndpointJoin ℝ) ⁻¹' periodCell L = periodCell L ×ˢ periodCell L :=
    Set.ext (periodLiftEndpointJoin_mem_cell hL)
  have hm := hp.restrict_preimage (s := periodCell (n := 8) L) (periodCell_measurable hL)
  rw [he] at hm
  unfold periodLiftCellMeasure
  rw [Measure.prod_restrict]
  exact hm

def periodLiftFrequencySplit :
    WholeFrequency9 ≃ᵐ (ℝ × Coordinates 8) :=
  (EuclideanSpace.measurableEquiv (Fin 9)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 9 => ℝ) 0)

theorem periodLiftFrequencySplit_measurePreserving : MeasurePreserving periodLiftFrequencySplit :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 9 => ℝ) (0 : Fin 9)).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 9))

@[simp] theorem periodLiftFrequencySplit_fst (ξ : WholeFrequency9) :
    (periodLiftFrequencySplit ξ).1 = ξ 0 := rfl

@[simp] theorem periodLiftFrequencySplit_snd (ξ : WholeFrequency9) (j : Fin 8) :
    (periodLiftFrequencySplit ξ).2 j = ξ j.succ := by
  change ξ ((0 : Fin 9).succAbove j) = _
  rw [Fin.succAbove_zero]

def periodLiftBridgeJoin : BridgeTransferSpaceTime ≃ᵐ ℝ × Coordinates 8 :=
  (MeasurableEquiv.refl ℝ).prodCongr (periodLiftEndpointJoin ℝ)

theorem periodLiftBridgeJoin_measurePreserving : MeasurePreserving periodLiftBridgeJoin :=
  (MeasurePreserving.id volume).prod (periodLiftEndpointJoin_measurePreserving ℝ)

end PAM4D
