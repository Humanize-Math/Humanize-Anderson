import FixedMass.PhysicalOrdinaryReachedWindow
import FixedMass.PhysicalCoupledGeometricPrefix

/-! The gap, weak rough tail, activation energy and input reach for the
actual prefixes used by the positive ordinary selection. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem physicalOrdinaryReachedWindow_rare_prefix_readout
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α ε Bclamp : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp)
    (strength C L δ a B H rate rareRate A z₀ z₁ T : ℝ) (hH : 0 ≤ H)
    {N : ℕ} (q : Fin N → ScreeningRadius) (j : ℕ) (hj : j ≤ N) (v : ℝ)
    (hv : v ∈ Icc ((j:ℝ)*Real.log a) (if j=N then T else ((j+1:ℕ):ℝ)*Real.log a)) :
    let U := clampedScreeningInitial hBclamp strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let r := r₀*Real.exp v
    let hr := mul_pos hr₀ (Real.exp_pos v)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let u := q ∘ Fin.castLE hj
    let μ := physicalScreeningProductLaw P L u
    let V := physicalScreeningOnProduct m hm U u
    let Y := fun p ↦ effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (V.operator p)
    PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H (ε*φ.radius) rate rareRate A z₀ z₁ T U q →
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (V.operator p)) ∧
    (∀ x w, w ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht r w Y x)ᶜ ≤
      ENNReal.ofReal (A*Real.exp (-(rate*L*w^2)))) ∧
    screeningScheduleInputReach u+ε*φ.radius ≤ H*r := by
  intro U r hr ht u μ V Y h
  refine ⟨ae_physicalScreeningOnProduct_gap_of_valid hm hr L U u (h.gap j hj v hv),?_,?_⟩
  · intro x w hw
    have hR := measure_physicalRoughKernelBad_eq_origin_tail φ W hm hr₀ hα hBclamp hε strength C L u v w x
    have hY : ordinaryEffectivePath hm r₀ V.operator v = Y := ordinaryEffectivePath_eq_at_logRadius hm hr₀ _ _
    change μ (physicalRoughKernelGood ht r w (ordinaryEffectivePath hm r₀ V.operator v) x)ᶜ = _ at hR
    rw [hY] at hR
    exact hR.le.trans (ENNReal.ofReal_le_ofReal (h.rough j hj v w hv hw))
  · exact (h.input_reach j hj).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hr₀.le) hH)

set_option maxHeartbeats 1600000 in
theorem physicalOrdinaryReachedWindow_rare_step_readout
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) {L δ a B H reach rate rareRate A z₀ z₁ T : ℝ}
    (ha : 1 < a) {N : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin N → ScreeningRadius) (i : Fin N)
    (h : PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H reach rate rareRate A z₀ z₁ T U q) :
    let Q := q i
    let u := physicalStagePrefix q i
    let v := u ∘ Fin.castSucc
    (Q.width = B*Q.radius ∧ Q.width ≤ 8 ∧ 0 < Q.delta ∧ Q.radius/2 ≤ 1) ∧
    physicalScreeningProductLaw P L v
      {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U v) p 0 < 5*Q.delta} ≤
        ENNReal.ofReal (Real.exp (-(rareRate*L))) := by
  intro Q u v
  obtain ⟨hQ,hW,hWS,hDel⟩ := h.stage_geometry i
  have hClk : (((i.val+1:ℕ):ℝ)*Real.log a) ≤ T := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (Real.log_pos ha).le).trans h.clock_lower
  have hRad : Q.radius ≤ r₀*Real.exp T := by
    rw [hQ,screeningRadius,← Real.exp_log (zero_lt_one.trans ha),← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hClk) hr₀.le
  have hRad' := hRad.trans h.radius_le_half
  refine ⟨⟨hW,hWS,hDel,by linarith only [hRad']⟩,?_⟩
  change _ ≤ _
  dsimp only [v,u]
  rw [physicalStagePrefix_castSucc_eq]
  exact h.activation i

theorem physicalOrdinaryReachedWindow_rare_fullStep_readout
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) {L δ a B H reach rate rareRate A z₀ z₁ T : ℝ}
    (ha : 1 < a) {N i : ℕ} (hi : i ≤ N) (U : ScreeningPotentialSection Ω) (q : Fin N → ScreeningRadius)
    (j : Fin N) (hj : j.val < i)
    (h : PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H reach rate rareRate A z₀ z₁ T U
      (q ∘ Fin.castLE hi)) :
    let Q := q j
    let u := q ∘ Fin.castLE j.isLt
    let v := u ∘ Fin.castSucc
    (Q.width = B*Q.radius ∧ Q.width ≤ 8 ∧ 0 < Q.delta ∧ Q.radius/2 ≤ 1) ∧
    physicalScreeningProductLaw P L v
      {p | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U v) p 0 < 5*Q.delta} ≤
        ENNReal.ofReal (Real.exp (-(rareRate*L))) := by
  intro Q u v
  let j' : Fin i := ⟨j.val,hj⟩
  have hM : ((q ∘ Fin.castLE hi) j') = Q := congrArg q (Fin.ext rfl)
  have hPrefix : physicalStagePrefix (q ∘ Fin.castLE hi) j' = u := by
    funext k
    exact congrArg q (Fin.ext rfl)
  have h' := physicalOrdinaryReachedWindow_rare_step_readout hm hr₀ hα ha U (q ∘ Fin.castLE hi) j' h
  dsimp only at h'
  rw [hM,hPrefix] at h'
  exact h'

theorem physicalOrdinaryRare_cutoff_in_reachedWindow {a T : ℝ} (ha : 1 < a) (i j : ℕ)
    (hT : T ∈ Icc ((i:ℝ)*Real.log a) (((i+1:ℕ):ℝ)*Real.log a)) :
    let k := i-j
    let v := if j=0 then T else (k:ℝ)*Real.log a
    v ∈ Icc ((k:ℝ)*Real.log a) (if k=i then T else ((k+1:ℕ):ℝ)*Real.log a) := by
  intro k v
  by_cases hj : j=0
  · subst j
    simpa only [k,v,Nat.sub_zero,if_pos rfl,mem_Icc] using And.intro hT.1 (le_refl T)
  · have hLo : (k:ℝ)*Real.log a ≤ (i:ℝ)*Real.log a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i j) (Real.log_pos ha).le
    have hUp : (k:ℝ)*Real.log a ≤ ((k+1:ℕ):ℝ)*Real.log a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Real.log_pos ha).le
    change (if j=0 then T else (k:ℝ)*Real.log a) ∈ _
    rw [if_neg hj]
    refine ⟨le_rfl,?_⟩
    split
    · exact hLo.trans hT.1
    · exact hUp

end FixedMass
