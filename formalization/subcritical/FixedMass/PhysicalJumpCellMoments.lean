import FixedMass.PhysicalJumpLocalHeat
import FixedMass.PhysicalJumpRareCellRate
import FixedMass.PhysicalJumpGridWeight
import FixedMass.NonlinearFiniteSumMoments

/-! All-order moments of the actual last-stage heat-probe insertions,
from the prefix one-centre activation estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem measurable_operator_pow_apply_random {Ω : Type*} [MeasurableSpace Ω]
    (R : Ω → UnitTorusOperator) (hR : ∀ f, Measurable (fun ω ↦ R ω f))
    (n : ℕ) {v : Ω → UnitTorusL2} (hv : Measurable v) :
    Measurable (fun ω ↦ ((R ω)^n) (v ω)) := by
  induction n with
  | zero => simpa only [pow_zero,ContinuousLinearMap.one_apply] using hv
  | succ n ih =>
    simp only [pow_succ',ContinuousLinearMap.mul_apply]
    exact measurable_operator_apply_random R hR ih

set_option maxHeartbeats 2600000 in
theorem exists_integral_norm_physicalJumpCellInsertions_pow_le_exp
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {N n : ℕ} (hN₀ : 0 < N)
      (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
      {L : ℝ}, 1 ≤ L →
      let r := (q (Fin.last n)).radius
      let hr := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*r → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      r/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ r →
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U₁.operator ω)) →
      let R₀ ω := screenedInverse m (r^2) hm (pow_pos hr 2) (U₀.operator ω)
      let R₁ ω := screenedInverse m (r^2) hm (pow_pos hr 2) (U₁.operator ω)
      let G (u : UnitTorus) := regularizedFree m (r^2) hm (pow_pos hr 2)
        (physicalHeatDomain (mul_pos hα (sq_pos_of_pos hr)) u)
      let A := physicalScreeningLastJumpSection m hm U q
      let Aᵢ (i : Fin 4 → Fin N) := A.restrictValue
        (unitCoarseGridSource N i) (measurableSet_unitCoarseGridSource N i)
      ∀ (x y : UnitTorus) (j k p : ℕ), 0 < p →
      let Z (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        ∑ i, ⟪G x,((R₁ ω)^j*(Aᵢ i).operator ω*(R₀ ω)^k) (G y)⟫_ℂ
      Measurable Z ∧ Integrable (fun ω ↦ ‖Z ω‖^p) μ ∧
      (∫ ω, ‖Z ω‖^p ∂μ) ≤
        (C*((2/δ)*r^2)^(j+k)*r⁻¹^10*Real.exp (-γ*(dist x y/r))*Real.exp (-((min (d/2) 1)*L/(p:ℝ))))^p := by
  obtain ⟨D,γ,hD,hγ,hLocal⟩ := exists_norm_heatProbe_screenedInversePowers_sourceCell_le hm hδ hα
  obtain ⟨A₀,hA₀,hGrid⟩ := exists_sum_physicalJumpGridWeight_le hγ
  let c := min (d/2) 1
  let C₀ := (2*(1+2*B))^4*(4/d)^2+1
  let C := (2*D)*max 1 C₀*A₀
  refine ⟨C,γ/2,by dsimp only [C]; positivity,half_pos hγ,?_⟩
  intro Ω _ P _ N n hN₀ U q L hL r hr hWidth hSmall hδ' hr₁ hπ hTime hNlo hNhi hRare
    μ U₀ U₁ hGap₀ hGap₁ R₀ R₁ G A Aᵢ x y j k p hp Z
  let z := unitCoarseGridCentre N
  let S := unitCoarseGridSource N
  let hS := measurableSet_unitCoarseGridSource N
  let b := (2/δ)*r^2
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let τ := r^2
  have hτ : 0 < τ := pow_pos hr 2
  let F (i : Fin 4 → Fin N) (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
    ⟪G x,((R₁ ω)^j*(Aᵢ i).operator ω*(R₀ ω)^k) (G y)⟫_ℂ
  have hR₀ : Measurable R₀ := measurable_screenedInverse_of_apply U₀.operator U₀.bound_nonneg
    U₀.operator_norm_le U₀.operator_measurable m τ hm hτ
  have hR₁ : Measurable R₁ := measurable_screenedInverse_of_apply U₁.operator U₁.bound_nonneg
    U₁.operator_norm_le U₁.operator_measurable m τ hm hτ
  have hF (i : Fin 4 → Fin N) : Measurable (F i) := by
    have h₀ : Measurable (fun ω ↦ ((R₀ ω)^k) (G y)) :=
      measurable_operator_pow_apply_random R₀ (fun f ↦ hR₀.apply_continuousLinearMap f) k measurable_const
    have hᵢ : Measurable (fun ω ↦ (Aᵢ i).operator ω (((R₀ ω)^k) (G y))) :=
      measurable_operator_apply_random (Aᵢ i).operator (Aᵢ i).operator_measurable h₀
    have h₁ : Measurable (fun ω ↦ ((R₁ ω)^j) ((Aᵢ i).operator ω (((R₀ ω)^k) (G y)))) :=
      measurable_operator_pow_apply_random R₁ (fun f ↦ hR₁.apply_continuousLinearMap f) j hᵢ
    have hI : Continuous (fun f : UnitTorusL2 ↦ ⟪G x,f⟫_ℂ) := continuous_const.inner continuous_id
    exact hI.measurable.comp h₁
  let w (i : Fin 4 → Fin N) := Real.exp (-γ*((dist x (z i)+dist y (z i))/r))
  let a := 2*D*b^(j+k)*r⁻¹^10
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let e := a*max 1 C₀*Real.exp (-(c*L/(p:ℝ)))
  have he : 0 ≤ e := by
    have hC₀ : 0 ≤ max 1 C₀ := zero_le_one.trans (le_max_left _ _)
    dsimp only [e]
    positivity
  have hCell (i : Fin 4 → Fin N) : Integrable (fun ω ↦ ‖F i ω‖^p) μ ∧
      (∫ ω, ‖F i ω‖^p ∂μ) ≤ (e*w i)^p := by
    let T := physicalJumpCellSupportEvent m hm U q (z i)
    have hSub : S i ⊆ Metric.closedBall (z i) (r/2) :=
      (unitCoarseGridSource_subset_ball hN₀ i).trans
        (Metric.closedBall_subset_closedBall (div_le_div_of_nonneg_right hNhi (by norm_num)))
    have hSupp : ∀ᵐ (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) ∂μ,
        ‖F i ω‖ ≤ T.indicator (fun _ ↦ a*w i) ω := by
      filter_upwards [hGap₀,hGap₁] with ω hGap₀ω hGap₁ω
      by_cases hT : ω ∈ T
      · rw [indicator_of_mem hT]
        have hSub' := hSub.trans (Metric.closedBall_subset_closedBall (half_le_self hr.le))
        have h₀ := hLocal hr hr₁ hπ hTime U₀ U₁ (Aᵢ i) ω hGap₀ω hGap₁ω (z i) x y (S i) (hS i) hSub'
          (ae_of_all _ fun u hu ↦ A.restrictValue_zero_outside (S i) (hS i) ω hu) j k
        refine h₀.trans_eq ?_
        change D*(2*r⁻¹^2)*b^(j+k)*r⁻¹^8*w i = _
        dsimp only [a]
        ring
      · rw [indicator_of_not_mem hT]
        have hZ := physicalJump_restrictValue_eq_zero_away_cellSupportEvent m hm U q (z i) (S i) (hS i) hSub ω hT
        change (Aᵢ i).operator ω = 0 at hZ
        dsimp only [F]
        rw [hZ,mul_zero,zero_mul,ContinuousLinearMap.zero_apply,inner_zero_right,norm_zero]
    have hRT : μ.real T ≤ C₀*Real.exp (-(c*L)) :=
      measureReal_physicalJumpCellSupportEvent_le P m hm U q hL hB hd (z i) hWidth hSmall hδ'
        (fun x _ ↦ hRare x)
    obtain ⟨hI,hLe⟩ := integral_norm_pow_le_exp_of_rare_support_set (hF i).norm T
      (mul_nonneg ha (Real.exp_nonneg _)) hSupp hRT hp
    exact ⟨hI,hLe.trans_eq (by dsimp only [e]; ring)⟩
  obtain ⟨hI,hLe⟩ := integral_norm_sum_pow_le μ F (fun i ↦ (hF i).aestronglyMeasurable) hp
    (fun i ↦ e*w i) (fun i ↦ mul_nonneg he (Real.exp_nonneg _)) hCell
  have hZ : Measurable Z := Finset.measurable_sum _ fun i _ ↦ hF i
  refine ⟨hZ,hI,hLe.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg he (Real.exp_nonneg _)) ?_ _)⟩
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hGrid hN₀ hr hNlo hNhi x y) he).trans_eq ?_
  dsimp only [C,e,a,b]
  ring

set_option maxHeartbeats 2600000 in
theorem exists_integral_norm_physicalJumpCellInsertions_pow_le
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {N n : ℕ} (hN₀ : 0 < N)
      (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
      {L : ℝ}, 1 ≤ L →
      let r := (q (Fin.last n)).radius
      let hr := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*r → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      r/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ r →
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U₁.operator ω)) →
      let R₀ ω := screenedInverse m (r^2) hm (pow_pos hr 2) (U₀.operator ω)
      let R₁ ω := screenedInverse m (r^2) hm (pow_pos hr 2) (U₁.operator ω)
      let G (u : UnitTorus) := regularizedFree m (r^2) hm (pow_pos hr 2)
        (physicalHeatDomain (mul_pos hα (sq_pos_of_pos hr)) u)
      let A := physicalScreeningLastJumpSection m hm U q
      let Aᵢ (i : Fin 4 → Fin N) := A.restrictValue
        (unitCoarseGridSource N i) (measurableSet_unitCoarseGridSource N i)
      ∀ (x y : UnitTorus) (j k p : ℕ), 0 < p →
      let Z (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        ∑ i, ⟪G x,((R₁ ω)^j*(Aᵢ i).operator ω*(R₀ ω)^k) (G y)⟫_ℂ
      Measurable Z ∧ Integrable (fun ω ↦ ‖Z ω‖^p) μ ∧
      (∫ ω, ‖Z ω‖^p ∂μ) ≤
        (C*((2/δ)*r^2)^(j+k)*r⁻¹^10*Real.exp (-γ*(dist x y/r))*(p : ℝ)/L)^p := by
  obtain ⟨C,γ,hC,hγ,hMom⟩ := exists_integral_norm_physicalJumpCellInsertions_pow_le_exp hm hδ hα hB hd
  let c := min (d/2) 1
  have hc : 0 < c := lt_min (half_pos hd) zero_lt_one
  refine ⟨C/c,γ,div_nonneg hC hc.le,hγ,?_⟩
  intro Ω _ P _ N n hN₀ U q L hL r hr hWidth hSmall hΔ hr₁ hπ hTime hNlo hNhi hRare
    μ U₀ U₁ hGap₀ hGap₁ R₀ R₁ G A Aᵢ x y j k p hp Z
  obtain ⟨hZ,hI,hLe⟩ := hMom P hN₀ U q hL hWidth hSmall hΔ hr₁ hπ hTime hNlo hNhi hRare
    hGap₀ hGap₁ x y j k p hp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  have hExp : Real.exp (-(c*L/(p:ℝ))) ≤ (p:ℝ)/(c*L) := by
    refine (exp_neg_mul_le_nat_ratio_pow (div_pos (mul_pos hc hL₀) hp₀) (p := 1) (by decide)).trans_eq ?_
    simp only [Nat.cast_one,pow_one]
    field_simp [hc.ne',hL₀.ne',hp₀.ne']
  let b := ((2/δ)*r^2)^(j+k)*r⁻¹^10*Real.exp (-γ*(dist x y/r))
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have h := mul_le_mul_of_nonneg_left hExp (mul_nonneg hC hb)
  refine ⟨hZ,hI,hLe.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  calc
    _ = (C*b)*Real.exp (-(c*L/(p:ℝ))) := by dsimp only [b,c]; ring
    _ ≤ (C*b)*((p:ℝ)/(c*L)) := h
    _ = _ := by dsimp only [b]; ring

end FixedMass
