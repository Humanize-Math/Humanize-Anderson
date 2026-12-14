import FixedMass.PhysicalJumpCellMoments
import FixedMass.PhysicalJumpFieldDifference

/-! Literal ordinary and marked last jumps have respectively the
physical inverse-sixth and inverse-fourth scales in their moments. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le_exp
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
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let DV (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        physicalHeatSmoothedKernel ht (effectivePotential K (U₁.operator ω)) (x,y) -
        physicalHeatSmoothedKernel ht (effectivePotential K (U₀.operator ω)) (x,y)
      let DJ (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        physicalHeatSmoothedKernel ht (effectiveMarked K (U₁.operator ω)) (x,y) -
        physicalHeatSmoothedKernel ht (effectiveMarked K (U₀.operator ω)) (x,y)
      (Integrable (fun ω ↦ ‖DV ω‖^p) μ ∧ (∫ ω, ‖DV ω‖^p ∂μ) ≤
        (C*r⁻¹^6*Real.exp (-γ*(dist x y/r))*Real.exp (-((min (d/2) 1)*L/(p:ℝ))))^p) ∧
      (Integrable (fun ω ↦ ‖DJ ω‖^p) μ ∧ (∫ ω, ‖DJ ω‖^p ∂μ) ≤
        (C*r⁻¹^4*Real.exp (-γ*(dist x y/r))*Real.exp (-((min (d/2) 1)*L/(p:ℝ))))^p) := by
  obtain ⟨C₀,γ,hC₀,hγ,hMom⟩ := exists_integral_norm_physicalJumpCellInsertions_pow_le_exp hm hδ hα hB hd
  let C := max (C₀*(2/δ)^2) (2*C₀*(2/δ)^3)
  have hC : 0 ≤ C := (show 0 ≤ C₀*(2/δ)^2 by positivity).trans (le_max_left _ _)
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ P _ N n hN₀ U q L hL r hr hWidth hSmall hδ' hr₁ hπ hTime hNlow hNhi
    hRare μ U₀ U₁ hGap₀ hGap₁ x y p hp ht K DV DJ
  let b := (2/δ)*r^2
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let f := Real.exp (-γ*(dist x y/r))*Real.exp (-((min (d/2) 1)*L/(p:ℝ)))
  have hf : 0 ≤ f := by dsimp only [f]; positivity
  let Z (j k : ℕ) (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
    let R₀ := screenedInverse m (r^2) hm (pow_pos hr 2) (U₀.operator ω)
    let R₁ := screenedInverse m (r^2) hm (pow_pos hr 2) (U₁.operator ω)
    let G (u : UnitTorus) := regularizedFree m (r^2) hm (pow_pos hr 2) (physicalHeatDomain ht u)
    let A := physicalScreeningLastJumpSection m hm U q
    let Aᵢ (i : Fin 4 → Fin N) := (A.restrictValue
      (unitCoarseGridSource N i) (measurableSet_unitCoarseGridSource N i)).operator ω
    ∑ i, ⟪G x,(R₁^j*Aᵢ i*R₀^k) (G y)⟫_ℂ
  have hZ (j k : ℕ) : Measurable (Z j k) ∧ Integrable (fun ω ↦ ‖Z j k ω‖^p) μ ∧
      (∫ ω, ‖Z j k ω‖^p ∂μ) ≤ (C₀*b^(j+k)*r⁻¹^10*f)^p := by
    obtain ⟨hMeas,hI,hLe⟩ := hMom P hN₀ U q hL hWidth hSmall hδ' hr₁ hπ hTime hNlow hNhi
      hRare hGap₀ hGap₁ x y j k p hp
    exact ⟨hMeas,hI,hLe.trans_eq (by dsimp only [b,f]; ring)⟩
  have hEq : ∀ᵐ ω ∂μ, DV ω = -Z 1 1 ω ∧ DJ ω = -(Z 2 1 ω+Z 1 2 ω) := by
    filter_upwards [hGap₀,hGap₁] with ω h₀ h₁
    obtain ⟨hV,hJ⟩ := physicalHeatSmoothedKernel_lastJump_eq_cell_insertions hN₀ hm hδ ht U q ω x y h₀ h₁
    constructor
    · simpa only [DV,Z,pow_one] using hV
    · simpa only [DJ,Z,pow_one,ContinuousLinearMap.add_apply,inner_add_right,Finset.sum_add_distrib] using hJ
  have hOrd : C₀*b^(1+1)*r⁻¹^10*f ≤ C*r⁻¹^6*Real.exp (-γ*(dist x y/r))*Real.exp (-((min (d/2) 1)*L/(p:ℝ))) := by
    have hId : b^(1+1)*r⁻¹^10 = (2/δ)^2*r⁻¹^6 := by dsimp only [b]; norm_num; field_simp [hr.ne',hδ.ne'] <;> ring
    rw [mul_assoc C₀, hId]
    calc
      _ = (C₀*(2/δ)^2)*r⁻¹^6*f := by ring
      _ ≤ C*r⁻¹^6*f := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left (C₀*(2/δ)^2) _) (by positivity)) hf
      _ = _ := by dsimp only [f] <;> ring
  have hMark : 2*(C₀*b^(2+1)*r⁻¹^10*f) ≤ C*r⁻¹^4*Real.exp (-γ*(dist x y/r))*Real.exp (-((min (d/2) 1)*L/(p:ℝ))) := by
    have hId : b^(2+1)*r⁻¹^10 = (2/δ)^3*r⁻¹^4 := by dsimp only [b]; norm_num; field_simp [hr.ne',hδ.ne'] <;> ring
    rw [mul_assoc C₀, hId]
    calc
      _ = (2*C₀*(2/δ)^3)*r⁻¹^4*f := by ring
      _ ≤ C*r⁻¹^4*f := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right (C₀*(2/δ)^2) (2*C₀*(2/δ)^3)) (by positivity)) hf
      _ = _ := by dsimp only [f] <;> ring
  constructor
  · have hEqV : (fun ω ↦ ‖DV ω‖^p) =ᵐ[μ] fun ω ↦ ‖Z 1 1 ω‖^p :=
      hEq.mono fun ω hω ↦ by simp only [hω.1,norm_neg]
    obtain ⟨_,hI,hLe⟩ := hZ 1 1
    refine ⟨hI.congr hEqV.symm,?_⟩
    rw [integral_congr_ae hEqV]
    exact hLe.trans (pow_le_pow_left₀ (by positivity) hOrd _)
  let F (i : Fin 2) := if i=0 then Z 2 1 else Z 1 2
  let B₀ := C₀*b^(2+1)*r⁻¹^10*f
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hF (i : Fin 2) : AEStronglyMeasurable (F i) μ ∧
      Integrable (fun ω ↦ ‖F i ω‖^p) μ ∧ (∫ ω, ‖F i ω‖^p ∂μ) ≤ B₀^p := by
    fin_cases i
    · change AEStronglyMeasurable (F 0) μ ∧ _
      simp only [F,if_pos rfl,B₀]
      exact ⟨(hZ 2 1).1.aestronglyMeasurable,(hZ 2 1).2⟩
    · change AEStronglyMeasurable (F 1) μ ∧ _
      simp only [F,show (1:Fin 2) ≠ 0 by decide,if_false,B₀]
      exact ⟨(hZ 1 2).1.aestronglyMeasurable,(hZ 1 2).2⟩
  obtain ⟨hI,hLe⟩ := integral_norm_sum_pow_le μ F (fun i ↦ (hF i).1) hp
    (fun _ ↦ B₀) (fun _ ↦ hB₀) (fun i ↦ (hF i).2)
  have hEqJ : (fun ω ↦ ‖DJ ω‖^p) =ᵐ[μ] fun ω ↦ ‖∑ i, F i ω‖^p :=
    hEq.mono fun ω hω ↦ by
      simp only [hω.2,norm_neg,Fin.sum_univ_two,F,if_pos rfl,if_true,
        show (1:Fin 2) ≠ 0 by decide,if_false]
  refine ⟨hI.congr hEqJ.symm,?_⟩
  rw [integral_congr_ae hEqJ]
  refine hLe.trans ?_
  rw [Fin.sum_univ_two,← two_mul]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hB₀) hMark _

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le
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
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let DV (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        physicalHeatSmoothedKernel ht (effectivePotential K (U₁.operator ω)) (x,y) -
        physicalHeatSmoothedKernel ht (effectivePotential K (U₀.operator ω)) (x,y)
      let DJ (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :=
        physicalHeatSmoothedKernel ht (effectiveMarked K (U₁.operator ω)) (x,y) -
        physicalHeatSmoothedKernel ht (effectiveMarked K (U₀.operator ω)) (x,y)
      (Integrable (fun ω ↦ ‖DV ω‖^p) μ ∧ (∫ ω, ‖DV ω‖^p ∂μ) ≤
        (C*r⁻¹^6*Real.exp (-γ*(dist x y/r))*(p : ℝ)/L)^p) ∧
      (Integrable (fun ω ↦ ‖DJ ω‖^p) μ ∧ (∫ ω, ‖DJ ω‖^p ∂μ) ≤
        (C*r⁻¹^4*Real.exp (-γ*(dist x y/r))*(p : ℝ)/L)^p) := by
  obtain ⟨C,γ,hC,hγ,hMom⟩ := exists_integral_norm_physicalHeatSmoothedKernel_lastJump_pow_le_exp hm hδ hα hB hd
  let c := min (d/2) 1
  have hc : 0 < c := lt_min (half_pos hd) zero_lt_one
  refine ⟨C/c,γ,div_nonneg hC hc.le,hγ,?_⟩
  intro Ω _ P _ N n hN₀ U q L hL r hr hWidth hSmall hΔ hr₁ hπ hTime hNlo hNhi hRare
    μ U₀ U₁ hGap₀ hGap₁ x y p hp ht K DV DJ
  obtain ⟨⟨hIV,hV⟩,⟨hIJ,hJ⟩⟩ := hMom P hN₀ U q hL hWidth hSmall hΔ hr₁ hπ hTime hNlo hNhi hRare
    hGap₀ hGap₁ x y p hp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp
  have hExp : Real.exp (-(c*L/(p:ℝ))) ≤ (p:ℝ)/(c*L) := by
    refine (exp_neg_mul_le_nat_ratio_pow (div_pos (mul_pos hc hL₀) hp₀) (p := 1) (by decide)).trans_eq ?_
    simp only [Nat.cast_one,pow_one]
    field_simp [hc.ne',hL₀.ne',hp₀.ne']
  have hScale (k : ℕ) :
      C*r⁻¹^k*Real.exp (-γ*(dist x y/r))*Real.exp (-(c*L/(p:ℝ))) ≤
        (C/c)*r⁻¹^k*Real.exp (-γ*(dist x y/r))*(p:ℝ)/L :=
    (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by ring)
  exact ⟨⟨hIV,hV.trans (pow_le_pow_left₀ (by positivity) (hScale 6) p)⟩,
    ⟨hIJ,hJ.trans (pow_le_pow_left₀ (by positivity) (hScale 4) p)⟩⟩

end FixedMass
