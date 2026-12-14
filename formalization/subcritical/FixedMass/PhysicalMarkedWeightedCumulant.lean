import FixedMass.PhysicalMarkedCenteredCumulant
import FixedMass.PhysicalCumulantWeightedOrder
import FixedMass.PhysicalOrdinaryMarkedCrude

/-! Near-field centered marked moments and true far clustering combine
in the weighted relative cumulant norm. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_physicalRelativeScreenedCumulant_weighted_of_centered_moments
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A : ℝ} {ell : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hCard : 2 ≤ Fintype.card I) (e : I × Bool ≃ Fin (ell+1)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r T : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → 0 ≤ T →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q+ε*φ.radius ≤ A*r →
      ∀ (marked : I → Bool),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun i p => if marked i then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ∀ (M : I → ℝ), (∀ i, 0 ≤ M i) →
      let X (i : I) := scaledScreenedKernelSlot hm hr hα (marked i) U
      (∀ i x y, eLpNorm (fun ω => X i x y ω-(if marked i then ∫ p,X i x y p ∂μ else 0))
        (Fintype.card I) μ ≤ ENNReal.ofReal (M i)) →
      scaledCumulantNorm (cumulantScalePower ell marked) r (physicalRelativeCumulant μ ht V e) ≤
        (16:ℝ)^ell*T^(4*ell)*(1+2*T)^8*(cumulantWeightSum I*∏ i,M i)+C*Real.exp (-(γ*T/4)) := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalRelativeScreenedCumulant_global_decay (P := P) hm hδ hα hA e
  obtain ⟨D,γ₀,hD,hγ₀,hSlot⟩ := exists_scaledScreenedKernelSlot_decay hm hδ hα
  obtain ⟨C,hC,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hγ ell
  refine ⟨C*B,γ,mul_nonneg hC hB,hγ,?_⟩
  intro n φ W Bclamp ε r T hBclamp hε hr hr₁ hπ hTime hT strength counterterm L q hPad
    marked μ U K ht V hGap M hM X hMom
  let F := physicalRelativeCumulant μ ht V e
  let d := ∏ i, if marked i then r^4 else r^6
  let G (z : Fin ell → UnitTorus) := (d:ℂ)*F z
  let N := cumulantWeightSum I*∏ i,M i
  have hd : 0 < d := Finset.prod_pos fun i _ => by split <;> positivity
  have hN : 0 ≤ N := mul_nonneg (cumulantWeightSum_nonneg I) (Finset.prod_nonneg fun i _ => hM i)
  have hF : Measurable F := by
    apply measurable_physicalRelativeCumulant
    intro i f
    cases h : marked i
    · simpa only [V,h,Bool.false_eq_true,if_false] using (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
    · simpa only [V,h,if_true] using (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst
  have hG : Measurable G := measurable_const.mul hF
  have hNear (z : Fin ell → UnitTorus) : ‖G z‖ ≤ N := by
    let a (i : I) := Fin.cons (α := fun _ => UnitTorus) 0 z (e (i,false))
    let b (i : I) := Fin.cons (α := fun _ => UnitTorus) 0 z (e (i,true))
    let c (i : I) := if marked i then ∫ p,X i (a i) (b i) p ∂μ else 0
    have hXm (i : I) : Measurable (X i (a i) (b i)) :=
      measurable_scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i)
    have hXb : ∀ᵐ ω ∂μ, ∀ i, ‖X i (a i) (b i) ω‖ ≤ D := hGap.mono fun ω hω i =>
      (hSlot hr hr₁ hπ hTime (marked i) U ω hω (a i) (b i)).trans
        (mul_le_of_le_one_right hD (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hγ₀.le) (div_nonneg dist_nonneg hr.le))))
    have hCb (i : I) : ‖c i‖ ≤ D := by
      cases h : marked i
      · simpa only [c,h,Bool.false_eq_true,if_false,norm_zero] using hD
      · have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := X i (a i) (b i)) (hXb.mono fun ω hω => hω i)
        simpa only [c,h,if_true,measureReal_univ_eq_one,mul_one] using hb
    have hEq : G z = uvOrderedCumulant μ (fun i => X i (a i) (b i)) := by
      have hSlots : (fun i => X i (a i) (b i)) = fun i p =>
          ((if marked i then r^4 else r^6 : ℝ):ℂ)*physicalHeatSmoothedKernel ht (V i p) (a i,b i) := by
        funext i p
        cases hi : marked i <;> simp [X,hi,scaledScreenedKernelSlot,scaledMarkedKernelSlot,scaledEffectiveKernelSlot,V,ht,K]
      rw [hSlots,uvOrderedCumulant_mul_slots,← Complex.ofReal_prod]
      rfl
    rw [hEq]
    exact norm_uvOrderedCumulant_le_of_centered_slotLpBounds μ hCard (fun i => X i (a i) (b i))
      hXm hD hXb c hCb M hM (fun i => hMom i (a i) (b i))
  have hFar (z : Fin ell → UnitTorus) : ‖G z‖ ≤ B*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
    have h := hDecay φ W hBclamp hε hr hr₁ hπ hTime strength counterterm L q hPad marked z hGap
    dsimp only [G]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_comm]
    exact (le_div_iff₀ hd).mp (by simpa only [F,d,neg_mul] using h)
  have h := hIntegral hr hT hN hB G hG hNear hFar
  have hEq : (fun z => uvScaledExteriorWeight r 8 z*‖G z‖) =
      fun z => d*(uvScaledExteriorWeight r 8 z*‖F z‖) := by
    funext z
    dsimp only [G]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    ring
  rw [hEq,integral_const_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (r^(4*ell))⁻¹ by positivity)
  unfold scaledCumulantNorm
  rw [cumulantScalePower_eq_ratio hr]
  change d/r^(4*ell)*_ ≤ _
  refine (le_of_eq (by ring)).trans (hh.trans_eq ?_)
  dsimp only [N]
  field_simp [hr.ne'] <;> ring

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedCumulantNorm_polylog_of_centered_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A strength B : ℝ} {k k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hStr : 0 < strength) (hB : 0 ≤ B) (hk : 0 < k)
    (e : Fin (k+1) × Bool ≃ Fin ((2*k+1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      1 ≤ L → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q+ε*φ.radius ≤ A*r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := fun (i : Fin (k+1)) p => if i=0 then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      let z := roughThreshold strength L k₀
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      let X (i : Fin (k+1)) := scaledScreenedKernelSlot hm hr hα (decide (i=0)) U
      (∀ i x y, eLpNorm (fun ω => X i x y ω-(if i=0 then ∫ p,X i x y p ∂μ else 0))
        (k+1) μ ≤ ENNReal.ofReal (B*(2*z))) →
      markedCumulantNorm k r (physicalRelativeCumulant μ ht F e) ≤
        C*(1+Real.log L)^((k+1)*k₀+4*(2*k+1)+8)*(strength*L^(-1/2:ℝ))^(k+1) := by
  have hCard : 2 ≤ Fintype.card (Fin (k+1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨D,γ,hD,hγ,h⟩ := exists_physicalRelativeScreenedCumulant_weighted_of_centered_moments
    (P := P) hm hδ hα hA hCard e
  let M := cumulantWeightSum (Fin (k+1))*B^(k+1)
  have hM : 0 ≤ M := mul_nonneg (cumulantWeightSum_nonneg _) (pow_nonneg hB _)
  obtain ⟨C,hC,hCut⟩ := exists_cumulant_log_split_bound hγ hStr hM hD (2*k+1) (k+1) k₀
  refine ⟨C,hC,?_⟩
  intro n φ W Bclamp ε r L hBclamp hε hr hL hr₁ hπ hTime counterterm q hReach μ U K ht F z hGap X hMom
  obtain ⟨T,hT,hCutT⟩ := hCut hL
  have hz : 0 ≤ z := by dsimp only [z,roughThreshold]; have := Real.log_nonneg hL; positivity
  let mark : Fin (k+1) → Bool := fun i => decide (i=0)
  have h' := h φ W hBclamp hε hr hr₁ hπ hTime hT strength counterterm L q hReach mark hGap
    (fun _ => B*(2*z)) (fun _ => by positivity)
    (fun i x y => by simpa only [mark,decide_eq_true_eq,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hMom i x y)
  have h'' : markedCumulantNorm k r (physicalRelativeCumulant μ ht F e) ≤
      (16:ℝ)^(2*k+1)*T^(4*(2*k+1))*(1+2*T)^8*(cumulantWeightSum (Fin (k+1))*(B*(2*z))^(k+1))+
        D*Real.exp (-(γ*T/4)) := by
    simpa only [mark,decide_eq_true_eq,cumulantScalePower_singleMarked,markedCumulantNorm,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h'
  refine h''.trans ?_
  simpa only [M,mul_pow,← mul_assoc] using hCutT

end FixedMass
