import FixedMass.PhysicalInitialHigherCumulants
import FixedMass.PhysicalOrdinaryScheduleCumulant
import FixedMass.PhysicalAnchoredTransport

/-! Initial third and higher ordinary cumulants evaluated with the
final smoothing radius, before integrating any screening source. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem UnitTorusMollifier.exists_initialHigherAtOutput_scaled_le (φ : UnitTorusMollifier)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (hS : 0 ≤ S) {k : ℕ} (hk : 3 ≤ k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε strength counterterm R : ℝ} (hε : 0 < ε) (hR : 0 < R),
      ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*coupling strength ε^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 → c*ε ≤ R →
      let r := c*ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let L := logCutoff ε
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ht := mul_pos hα (sq_pos_of_pos hR)
      let g := coupling strength ε
      aritySpatialScale R k * endpointAnchoredNorm R 8
        (physicalOrdinaryScheduleCumulant (r₀ := r) P hm ht U L q k 0) ≤
          ENNReal.ofReal (C * (R/r)^(4-2*(k : ℤ)) * (1-Real.log g)^(4*(2*k-1)+8)*g^(k+1)) := by
  obtain ⟨A,hA,hInit⟩ := φ.exists_initialHigherCumulant_weighted_le hm hδ hδsmall hα hc hB hS hk e
    (P := P)
  obtain ⟨D,hD,hTransport⟩ := exists_physicalOrdinaryCumulant_anchored_scaleTransport hα k e
  let C := (max 1 D)*A
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hA
  refine ⟨C,hC,?_⟩
  intro W ε strength counterterm R hε hR hε₁ hstrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime hrR r q L U ht g
  have hr : 0 < r := mul_pos hc hε
  let μ := physicalScreeningProductLaw P L q
  let U' := physicalScreeningOnProduct m hm U q
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V (ω : Ω × (Fin 0 → UnitTorusCandidate)) := effectivePotential K (U'.operator ω)
  let ta := mul_pos hα (sq_pos_of_pos hr)
  let F (z : Fin (2*k-1) → UnitTorus) := physicalRelativeCumulant μ ta (fun _ : Fin k ↦ V) e z
  have hI : ordinaryCumulantNorm k r F ≤ A*(1-Real.log g)^(4*(2*k-1)+8)*g^(k+1) := by
    have hh := hInit W hε hε₁ hstrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime
    have he := funext (physicalRelativeCumulant_empty_schedule_eq (P := P) hm hr ta U L q e)
    dsimp only [F,V,U',μ,K]
    rwa [he]
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hc₀ : 0 < 3*δ/r^2 := div_pos (by positivity) (sq_pos_of_pos hr)
  let M := U'.bound+U'.bound^2*(3*δ/r^2)⁻¹
  have hM : 0 ≤ M := add_nonneg U'.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U'.operator U'.bound_nonneg U'.operator_norm_le U'.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hVB (ω : Ω × (Fin 0 → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    have hGap : physicalScreeningGapAt m hm hr (3*δ) (U'.operator ω) := by
      rw [physicalScreeningOnProduct_empty_operator hm U q ω]
      exact hGap₀ ω.1
    have hh := (effective_fields_norm_le hm (sq_pos_of_pos hr) hc₀ _
      (U'.operator_inner_symmetric ω) hGap).1
    exact hh.trans (add_le_add (U'.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U'.operator_norm_le ω) _) (inv_nonneg.mpr hc₀.le)))
  have hS {t : ℝ} (ht' : 0 < t) (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ ht' (fun _ : Fin k ↦ V) (fun i ↦ a+x i) =
        physicalHeatCumulant μ ht' (fun _ : Fin k ↦ V) x :=
    physicalEffectiveCumulant_translate ht' φ W m (r^2) hm (pow_pos hr 2) hB.le hε strength counterterm L q
      (fun _ : Fin k ↦ false) x a
  have hg₀ : 0 < g := div_pos hstrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let J := (1-Real.log g)^(4*(2*k-1)+8)*g^(k+1)
  have hJ : 0 ≤ J := mul_nonneg
    (pow_nonneg (by linarith only [Real.log_nonpos hg₀.le hg₁]) _) (pow_nonneg hg₀.le _)
  have hJ₀ : ordinaryCumulantNorm k r F ≤ A*J := hI.trans_eq (mul_assoc _ _ _)
  rw [physicalOrdinaryScheduleCumulant_eq_radius P hm hr ht hr U L q k 0 (by rw [Real.exp_zero,one_mul])]
  change aritySpatialScale R k * endpointAnchoredNorm R 8 (physicalHeatCumulant μ ht (fun _ : Fin k ↦ V)) ≤ _
  rcases hrR.lt_or_eq with hLt | hEq
  · have hh := hTransport μ hr hLt hM (fun _ ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB) (hS ta) (hS ht)
    rw [physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ ta hr k (fun _ ↦ V) e
      (fun _ ↦ hV) (hS ta) (integrable_weighted_physicalRelativeCumulant_of_operator_bound μ ta hr hM
        (fun _ ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB) e)] at hh
    have hPow : 0 ≤ (R/r)^(4-2*(k : ℤ)) := zpow_nonneg (div_nonneg hR.le hr.le) _
    have hMax : 0 ≤ max 1 D := zero_le_one.trans (le_max_left _ _)
    have hD' : D*(R/r)^(4-2*(k : ℤ)) ≤ max 1 D*(R/r)^(4-2*(k : ℤ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hPow
    refine hh.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hD') (ENNReal.ofReal_le_ofReal hJ₀)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg hMax hPow)]
    dsimp only [C,J]
    congr 1
    ring
  · subst R
    have hSelf : c*ε/r = 1 := div_self hr.ne'
    rw [hSelf,one_zpow,mul_one]
    rw [physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ ta hr k (fun _ ↦ V) e
      (fun _ ↦ hV) (hS ta) (integrable_weighted_physicalRelativeCumulant_of_operator_bound μ ta hr hM
        (fun _ ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB) e)]
    apply ENNReal.ofReal_le_ofReal
    refine hJ₀.trans ?_
    change A*J ≤ ((max 1 D)*A) * _ * _
    rw [mul_assoc, mul_assoc (max 1 D)]
    exact le_mul_of_one_le_left (mul_nonneg hA hJ) (le_max_left _ _)

set_option maxHeartbeats 850000 in
theorem UnitTorusMollifier.exists_initialHigherAtOutput_le (φ : UnitTorusMollifier)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (hS : 0 ≤ S) {k : ℕ} (hk : 3 ≤ k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε strength counterterm R : ℝ} (hε : 0 < ε) (hR : 0 < R),
      ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*coupling strength ε^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 → c*ε ≤ R →
      let r := c*ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let L := logCutoff ε
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ht := mul_pos hα (sq_pos_of_pos hR)
      let g := coupling strength ε
      aritySpatialScale R k * endpointAnchoredNorm R 8
        (physicalOrdinaryScheduleCumulant (r₀ := r) P hm ht U L q k 0) ≤
          ENNReal.ofReal (C * (1-Real.log g)^(4*(2*k-1)+8)*g^(k+1)) := by
  obtain ⟨C,hC,h⟩ := φ.exists_initialHigherAtOutput_scaled_le (P := P) hm hδ hδsmall hα hc hB hS hk e
  refine ⟨C,hC,?_⟩
  intro W ε strength counterterm R hε hR hε₁ hstrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime hrR r q L U ht g
  refine (h W hε hR hε₁ hstrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime hrR).trans ?_
  have hr : 0 < r := mul_pos hc hε
  have hp : (4-2*(k : ℤ)) ≤ 0 := by omega
  have hPow := zpow_le_one_of_nonpos₀ ((le_div_iff₀ hr).2 (by simpa only [one_mul] using hrR)) hp
  have hg₀ : 0 < g := div_pos hstrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  have hLog : 0 ≤ 1-Real.log g := by linarith only [Real.log_nonpos hg₀.le hg₁]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hPow)
    (pow_nonneg hLog _)) (pow_nonneg hg₀.le _)

end FixedMass
