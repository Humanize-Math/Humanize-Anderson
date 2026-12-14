import PAM4D.TaggedProjectedShort

/-!
# Haar reindexing at the actual covariance endpoints
-/

open Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

private def taggedEndpointPairSlotEquiv4 : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Bool where
  toFun
    | .inl j => (0, decide (j = 1))
    | .inr j => (1, decide (j = 1))
  invFun x := if x.1 = 0 then .inl (if x.2 then 1 else 0) else .inr (if x.2 then 1 else 0)
  left_inv := by rintro (j | j) <;> fin_cases j <;> rfl
  right_inv := by rintro ⟨j,b⟩; fin_cases j <;> cases b <;> rfl

/-- Measure-preserving identification of physical endpoint pairs with
the slot and left/right endpoint labeling used by the Wilson hierarchy. -/
def taggedCovarianceEndpointArrayEquiv4 : TaggedCovarianceEndpoints4 L ≃ᵐ (Fin 2 × Bool → T) :=
  let e := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => T)).symm
  let j := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => T)).symm
  (e.prodCongr e).trans (j.trans (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Bool => T)
    taggedEndpointPairSlotEquiv4))

theorem taggedCovarianceEndpointArrayEquiv4_measurePreserving :
    MeasurePreserving (taggedCovarianceEndpointArrayEquiv4 (L := L)) volume volume := by
  let μ : Measure T := volume
  have hPair := (volume_preserving_piFinTwo (fun _ : Fin 2 => T)).symm
  have hJoin := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => μ)
  have hReindex := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Bool => T) taggedEndpointPairSlotEquiv4
  exact hReindex.comp (hJoin.comp (hPair.prod hPair))

omit [Fact (0 < L)] in
theorem taggedCovarianceEndpointArrayEquiv4_left (z : TaggedCovarianceEndpoints4 L) (i : Fin 2) :
    taggedCovarianceEndpointArrayEquiv4 z (i,false) = taggedCovarianceExteriorLeft4 i z := by
  fin_cases i <;> rfl

omit [Fact (0 < L)] in
theorem taggedCovarianceEndpointArrayEquiv4_right (z : TaggedCovarianceEndpoints4 L) (i : Fin 2) :
    taggedCovarianceEndpointArrayEquiv4 z (i,true) = taggedCovarianceExteriorRight4 i z := by
  fin_cases i <;> rfl

/-- The projected covariance source uses the exact same full Haar
integral in pair or slot-array order. -/
theorem taggedProjectedCovarianceConnectorSource4_eq_arrayIntegral {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : Fin 2 → ℂ) (G Q : Fin 2 → ℂ[X]) (M : ℕ)
    {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (A : Ω → C(T, ℂ)) (H : Fin 2 → T → ℂ) :
    taggedProjectedCovarianceConnectorSource4 (P := P) hu huRe m G Q M hτ s A H =
      ((L^4 : ℝ)⁻¹) • ∑ n ∈ taggedProjectionDegreeTuples (V := Fin 2) M,
        (∫ z : Fin 2 × Bool → T, wilsonEndpointSourceWithConnector4 (P := P) hu huRe m G Q
          (fun _ => M) (fun i => (n i : ℕ)) hτ s A (fun i => z (i,false)) (fun i => z (i,true)) H) •
            taggedSlotMonomial M id (fun i => (n i : ℕ)) := by
  unfold taggedProjectedCovarianceConnectorSource4
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  let F (z : Fin 2 × Bool → T) := wilsonEndpointSourceWithConnector4 (P := P) hu huRe m G Q
    (fun _ => M) (fun i => (n i : ℕ)) hτ s A (fun i => z (i,false)) (fun i => z (i,true)) H
  change _ = ∫ z, F z
  rw [← taggedCovarianceEndpointArrayEquiv4_measurePreserving.integral_comp' F]
  simp only [F, taggedCovarianceEndpointArrayEquiv4_left, taggedCovarianceEndpointArrayEquiv4_right]

end PAM4D
