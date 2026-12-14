import PAM4D.EndpointAnchoredNorm

/-!
# Exact comparison with the ordered ultraviolet profile norm
-/

open Function MeasureTheory Set
open scoped Classical ENNReal

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

private theorem uvVertexDiameter_range_eq {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (z : Fin (n + 1) → X) : uvVertexDiameter z = Metric.diam (Set.range z) := by
  apply le_antisymm
  · unfold uvVertexDiameter
    exact Finset.sup'_le _ _ fun p _ ↦ Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded
      (mem_range_self p.1) (mem_range_self p.2)
  · refine Metric.diam_le_of_forall_dist_le (uvVertexDiameter_nonneg _) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) ↦ dist (z p.1) (z p.2))
      (Finset.mem_univ (i, j))

theorem relativeEndpointWeight_eq_uvScaledExteriorWeight {n : ℕ} (r : ℝ) (P : ℕ) (z : Fin n → T) :
    relativeEndpointWeight r P z = ENNReal.ofReal (uvScaledExteriorWeight r P z) := by
  unfold relativeEndpointWeight spatialWeight uvScaledExteriorWeight
  rw [Real.rpow_natCast, uvVertexDiameter_range_eq, Fin.range_cons]

def orderedAnchoredProfile {I : Type*} {n : ℕ} (F : (I → T) → ℂ) (i : I)
    (ord : Fin n ≃ OtherEndpoint i) (z : Fin n → T) : ℂ :=
  F (fillEndpoint i 0 (fun j ↦ z (ord.symm j)))

omit [Fact (0 < L)] in
theorem orderedAnchoredProfile_measurable {I : Type*} {n : ℕ} (F : (I → T) → ℂ) (hF : Measurable F)
    (i : I) (ord : Fin n ≃ OtherEndpoint i) : Measurable (orderedAnchoredProfile F i ord) := by
  have h : Measurable (fun z : Fin n → T ↦ ((0 : T), fun j : OtherEndpoint i ↦ z (ord.symm j))) :=
    measurable_const.prodMk (measurable_pi_lambda _ fun j ↦ measurable_pi_apply (ord.symm j))
  exact hF.comp ((measurable_fillEndpoint i).comp h)

omit [Fact (0 < L)] in
theorem orderedAnchoredProfile_continuous {I : Type*} {n : ℕ} (F : (I → T) → ℂ) (hF : Continuous F)
    (i : I) (ord : Fin n ≃ OtherEndpoint i) : Continuous (orderedAnchoredProfile F i ord) := by
  have h : Continuous (fun z : Fin n → T ↦ ((0 : T), fun j : OtherEndpoint i ↦ z (ord.symm j))) :=
    continuous_const.prodMk (continuous_pi fun j ↦ continuous_apply (ord.symm j))
  exact hF.comp ((continuous_fillEndpoint i).comp h)

/-- Reindex the complete stationary anchored norm to precisely the
finite ordered profile and intrinsic diameter used by the UV estimates. -/
theorem endpointAnchoredNorm_eq_ordered {I : Type*} [Fintype I] {n : ℕ}
    (r : ℝ) (P : ℕ) (F : (I → T) → ℂ)
    (hF : Measurable F) (hFS : ∀ a z, F (fun j ↦ a + z j) = F z)
    (i : I) (ord : Fin n ≃ OtherEndpoint i) :
    endpointAnchoredNorm r P F =
      ∫⁻ z : Fin n → T, ENNReal.ofReal (uvScaledExteriorWeight r P z) * ‖orderedAnchoredProfile F i ord z‖ₑ := by
  rw [endpointAnchoredNorm_eq_relative r P F hF hFS i]
  let e := MeasurableEquiv.piCongrLeft (fun _ : OtherEndpoint i ↦ T) ord
  have he := volume_measurePreserving_piCongrLeft (fun _ : OtherEndpoint i ↦ T) ord
  let f (z : OtherEndpoint i → T) := relativeEndpointWeight r P z * ‖F (fillEndpoint i 0 z)‖ₑ
  refine (MeasurePreserving.lintegral_map_equiv f e he).trans ?_
  apply lintegral_congr
  intro z
  have hz (j : Fin n) : e z (ord j) = z j :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ T) ord z j
  have hE : e z = (fun j ↦ z (ord.symm j)) := by
    funext j
    simpa only [Equiv.apply_symm_apply] using hz (ord.symm j)
  have hRange : Set.range (e z) = Set.range z := by
    ext t
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨ord.symm j, (congrFun hE j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ord j, hz j⟩
  have hWeight : relativeEndpointWeight r P (e z) = relativeEndpointWeight r P z := by
    unfold relativeEndpointWeight
    rw [hRange]
  change f (e z) = _
  unfold f
  rw [hWeight, relativeEndpointWeight_eq_uvScaledExteriorWeight, hE]
  rfl

theorem endpointAnchoredNorm_eq_uvWeightedL1 {I : Type*} [Fintype I] {n : ℕ}
    {r : ℝ} (hr : 0 < r) (P : ℕ) (F : (I → T) → ℂ)
    (hF : Measurable F) (hFS : ∀ a z, F (fun j ↦ a + z j) = F z)
    (i : I) (ord : Fin n ≃ OtherEndpoint i)
    (hI : Integrable (fun z : Fin n → T ↦ uvScaledExteriorWeight r P z * ‖orderedAnchoredProfile F i ord z‖)) :
    endpointAnchoredNorm r P F =
      ENNReal.ofReal (uvWeightedL1 volume (uvScaledExteriorWeight r P) (orderedAnchoredProfile F i ord)) := by
  have hW (z : Fin n → T) : 0 ≤ uvScaledExteriorWeight r P z :=
    zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)
  rw [endpointAnchoredNorm_eq_ordered r P F hF hFS i ord, uvWeightedL1,
    ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun z ↦ mul_nonneg (hW z) (norm_nonneg _))]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul (hW z), ofReal_norm_eq_enorm]

theorem endpointAnchoredNorm_eq_uvWeightedL1_of_continuous {I : Type*} [Fintype I] {n : ℕ}
    {r : ℝ} (hr : 0 < r) (P : ℕ) (F : (I → T) → ℂ)
    (hF : Measurable F) (hC : Continuous F) (hFS : ∀ a z, F (fun j ↦ a + z j) = F z)
    (i : I) (ord : Fin n ≃ OtherEndpoint i) :
    endpointAnchoredNorm r P F =
      ENNReal.ofReal (uvWeightedL1 volume (uvScaledExteriorWeight r P) (orderedAnchoredProfile F i ord)) := by
  have hCP := (uvScaledExteriorWeight_continuous (n := n) r P L).mul
    (orderedAnchoredProfile_continuous F hC i ord).norm
  exact endpointAnchoredNorm_eq_uvWeightedL1 hr P F hF hFS i ord
    (hCP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end PAM4D
