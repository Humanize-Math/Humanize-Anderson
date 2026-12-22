import Critical.PairSourceSplit

/-! Endpoint costs of a split using a general connector. The two
bounds have opposite powers of the smoothing radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceEndpointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceEndpointProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000


structure JoinerCost (H : UnitTorus → ℂ) (r C : ℝ) : Prop where
  positive : 0 < r
  nonneg : 0 ≤ C
  continuous : Continuous H
  point : ∀ x, ‖H x‖ ≤ C*r⁻¹^2
  total : (∫⁻ x, compactTorusHeatWeight 1 r 8 x * ‖H x‖ₑ) ≤ ENNReal.ofReal (C * r ^ 2)

namespace JoinerCost

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {C r t : ℝ} {H : UnitTorus → ℂ}

theorem up (h : JoinerCost H r C) (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (i : I) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) :
      let k := Fintype.card I
      let F := physicalHeatCumulant P ht
        (fun _ : Option (Option {j : I // j ∈ hierarchyRemaining i}) ↦ V)
      (∀ a x, F (fun j ↦ a+x j) = F x) →
      aritySpatialScale r k * endpointAnchoredNorm r 8
        (endpointUpwardSource (physicalUpwardDaughter P ht V i) H) ≤
      ENNReal.ofReal C * (aritySpatialScale r (k+1) * endpointAnchoredNorm r 8 F) := by
  intro k F hFS
  have hr := h.positive
  have hF : Measurable F := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)
  let e := upwardEndpointEquiv i
  have hNorm : endpointAnchoredNorm r 8 (physicalUpwardDaughter P ht V i) = endpointAnchoredNorm r 8 F :=
    endpointAnchoredNorm_reindex (none : Option (Option (I × Bool))) e.symm r 8 F hF hFS
  rw [← hNorm]
  refine endpointAnchoredNorm_upward_normalized (i,false) hr 8 k
    (physicalUpwardDaughter P ht V i) H (physicalUpwardDaughter_measurable P ht V hV i)
    h.continuous.measurable (fun a z ↦ hFS a (z ∘ e)) _ _
    (fun z => by rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (h.point z)) ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg r), show r ^ 2 * (C * r⁻¹ ^ 2) = C by field_simp [hr.ne']]

theorem binary (h : JoinerCost H r C) (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (i : I) {S : Finset I} (hS : S ⊆ hierarchyRemaining i)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hVB : ∀ ω, ‖V ω‖ ≤ M) :
      let k := Fintype.card I
      let F := physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ S} ↦ V)
      let G := physicalHeatCumulant P ht (fun _ : Option {j : I // j ∈ hierarchyRemaining i \ S} ↦ V)
      (∀ a x, F (fun j ↦ a+x j) = F x) → (∀ a x, G (fun j ↦ a+x j) = G x) →
      aritySpatialScale r k * endpointAnchoredNorm r 8
        (fun x ↦ endpointBinarySource (physicalBinaryDaughter P ht V false) (physicalBinaryDaughter P ht V true)
          H (x ∘ binaryExteriorEquiv i hS)) ≤
      (ENNReal.ofReal C * (aritySpatialScale r (S.card+1) * endpointAnchoredNorm r 8 F)) *
        (aritySpatialScale r ((hierarchyRemaining i \ S).card+1) * endpointAnchoredNorm r 8 G) := by
  intro k F G hFS hGS
  have hr := h.positive
  have hK := h.nonneg
  let T := hierarchyRemaining i \ S
  let L : (Option (Option ({j : I // j ∈ S} × Bool)) → UnitTorus) → ℂ :=
    physicalBinaryDaughter P ht V false
  let R : (Option (Option ({j : I // j ∈ T} × Bool)) → UnitTorus) → ℂ :=
    physicalBinaryDaughter P ht V true
  let EL := binaryDaughterEndpointEquiv (J := {j : I // j ∈ S}) false
  let ER := binaryDaughterEndpointEquiv (J := {j : I // j ∈ T}) true
  let E := binaryExteriorEquiv i hS
  have hLm : Measurable L := physicalBinaryDaughter_measurable P ht V hV false
  have hRm : Measurable R := physicalBinaryDaughter_measurable P ht V hV true
  have hHm : Measurable H := h.continuous.measurable
  have hLS (a : UnitTorus) (z : Option (Option ({j : I // j ∈ S} × Bool)) → UnitTorus) :
      L (fun j ↦ a+z j) = L z := hFS a (z ∘ EL)
  have hRS (a : UnitTorus) (z : Option (Option ({j : I // j ∈ T} × Bool)) → UnitTorus) :
      R (fun j ↦ a+z j) = R z := hGS a (z ∘ ER)
  have hLm' : Measurable F := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)
  have hRm' : Measurable G := measurable_physicalHeatCumulant P ht _ (fun _ ↦ hV)
  have hLN : endpointAnchoredNorm r 8 L = endpointAnchoredNorm r 8 F :=
    endpointAnchoredNorm_reindex none EL.symm r 8 F hLm' hFS
  have hRN : endpointAnchoredNorm r 8 R = endpointAnchoredNorm r 8 G :=
    endpointAnchoredNorm_reindex none ER.symm r 8 G hRm' hGS
  have hQN : endpointAnchoredNorm r 8 (fun x ↦ endpointBinarySource L R H (x ∘ E)) =
      endpointAnchoredNorm r 8 (endpointBinarySource L R H) :=
    endpointAnchoredNorm_reindex (i,false) E.symm r 8 (endpointBinarySource L R H)
      (endpointBinarySource_measurable L R H hLm hRm hHm)
      (fun a z ↦ endpointBinarySource_stationary L R H hLS hRS a z)
  obtain ⟨A,hAb⟩ := (physicalHeatCumulant_measurable_bounded P ht hM
    (fun _ : Option {j : I // j ∈ S} ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB)).2
  obtain ⟨B,hBb⟩ := (physicalHeatCumulant_measurable_bounded P ht hM
    (fun _ : Option {j : I // j ∈ T} ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB)).2
  have hA : 0 ≤ A := (norm_nonneg _).trans (hAb (fun _ ↦ 0))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBb (fun _ ↦ 0))
  have hHb := h.point
  have hI (x : Option ({j : I // j ∈ S} × Bool) → UnitTorus)
      (y : Option ({j : I // j ∈ T} × Bool) → UnitTorus) :
      Integrable (fun z : UnitTorus × UnitTorus ↦
        L (unoptionEndpoints (x,z.1))*H (z.1-z.2)*R (unoptionEndpoints (y,z.2)))
          ((volume : Measure UnitTorus).prod volume) := by
    have hMeas : Measurable (fun z : UnitTorus × UnitTorus ↦
        L (unoptionEndpoints (x,z.1))*H (z.1-z.2)*R (unoptionEndpoints (y,z.2))) :=
      ((hLm.comp (measurable_unoptionEndpoints.comp (measurable_const.prodMk measurable_fst))).mul
        (hHm.comp (measurable_fst.sub measurable_snd))).mul
          (hRm.comp (measurable_unoptionEndpoints.comp (measurable_const.prodMk measurable_snd)))
    refine (integrable_const (A*(C*r⁻¹^2)*B)).mono' hMeas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (hAb _) (hHb _) (norm_nonneg _) hA) (hBb _) (norm_nonneg _)
      (mul_nonneg hA (by positivity))
  have hArity : S.card+1+(T.card+1) = k+1 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hS
    have hR : (hierarchyRemaining i).card = k-1 := by simp [hierarchyRemaining,k]
    have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨i⟩
    change T.card+S.card = _ at hCard
    omega
  change aritySpatialScale r k * endpointAnchoredNorm r 8 (fun x ↦ endpointBinarySource L R H (x ∘ E)) ≤ _
  rw [hQN,← hLN,← hRN]
  refine endpointAnchoredNorm_binary_normalized (none : Option ({j : I // j ∈ S} × Bool))
    hr 8 hArity L R H hLm hRm hHm hLS hRS hI _ ?_
  refine (mul_le_mul_left' h.total _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), show r⁻¹ ^ 2 * (C * r ^ 2) = C by field_simp [hr.ne']]

end JoinerCost

end Critical.Shield.Alarm.Mass.Force.Mean
