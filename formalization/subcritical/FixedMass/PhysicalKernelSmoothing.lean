import FixedMass.PhysicalHeatCumulant
import PAM4D.EndpointSmoothing
import PAM4D.StochasticProductCumulant

/-! Extra smoothing at each endpoint of the physical kernel equals
heat convolution at that endpoint. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

variable {L : ℝ} [Fact (0 < L)]

private theorem physicalHeatVector_congr_time {s t : ℝ} {hs : 0 < s} {ht : 0 < t}
    (h : s = t) (x : PAMTorus L) : physicalHeatVector hs x = physicalHeatVector ht x := by
  subst t
  rfl

set_option maxHeartbeats 850000 in
theorem physicalHeatVector_integral_smul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : PAMTorus L) :
    (∫ y, torusHeatKernel L s (x, y) • physicalHeatVector ht y) = physicalHeatVector (add_pos hs ht) x := by
  let F (y : PAMTorus L) := torusHeatKernel L s (x, y) • physicalHeatVector ht y
  have hC : Continuous F := (((physicalHeatKernelContinuous s hs).continuous).comp
    (continuous_const.prodMk continuous_id)).smul (continuous_physicalHeatVector ht)
  have hI : Integrable F := hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply ext_inner_left (𝕜 := ℂ)
  intro f
  rw [← integral_inner (𝕜 := ℂ) hI f]
  let G (y : PAMTorus L) := torusHeatKernel L s (x, y) * ⟪physicalHeatVector ht y,f⟫_ℂ
  have hG : Continuous G := ((physicalHeatKernelContinuous s hs).continuous.comp
    (continuous_const.prodMk continuous_id)).mul ((continuous_physicalHeatVector ht).inner continuous_const)
  have hGi : Integrable G := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hConj : (∫ y, conj (G y)) = conj (∫ y, G y) := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hGi
  have hReal (y : PAMTorus L) : conj (torusHeatKernel L s (x,y)) = torusHeatKernel L s (x,y) := Complex.conj_ofReal _
  calc
    _ = ∫ y, conj (G y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by
        change ⟪f, torusHeatKernel L s (x,y) • physicalHeatVector ht y⟫_ℂ =
          conj (torusHeatKernel L s (x,y) * ⟪physicalHeatVector ht y,f⟫_ℂ)
        rw [inner_smul_right, map_mul, hReal, inner_conj_symm]
    _ = conj (∫ y, G y) := hConj
    _ = conj ⟪physicalHeatVector hs x, torusFourierHeat t ht.le f⟫_ℂ := by
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector hs x, physicalHeat_apply_eventuallyEq_inner ht f]
        with y h₁ h₂
      rw [RCLike.inner_apply, h₁, h₂]
      change torusHeatKernel L s (x,y) * ⟪physicalHeatVector ht y,f⟫_ℂ =
        ⟪physicalHeatVector ht y,f⟫_ℂ * conj (torusHeatKernel L s (x,y))
      rw [hReal, mul_comm]
    _ = _ := by
      rw [← torusFourierHeat_inner_symmetric ht.le, physicalHeatVector_add ht hs, inner_conj_symm]
      rw [physicalHeatVector_congr_time (add_comm t s) x]

set_option maxHeartbeats 850000 in
theorem physicalHeatSmoothedKernel_integral_endpoints {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : PhysicalTorusOperator L) (x y : PAMTorus L) :
    physicalHeatSmoothedKernel (add_pos hs ht) V (x,y) =
      ∫ a, ∫ b, torusHeatKernel L s (x,a) * torusHeatKernel L s (y,b) * physicalHeatSmoothedKernel ht V (a,b) := by
  let A (a : PAMTorus L) := torusHeatKernel L s (x,a) • physicalHeatVector ht a
  let B (b : PAMTorus L) := torusHeatKernel L s (y,b) • physicalHeatVector ht b
  have hA : Continuous A := ((physicalHeatKernelContinuous s hs).continuous.comp
    (continuous_const.prodMk continuous_id)).smul (continuous_physicalHeatVector ht)
  have hB : Continuous B := ((physicalHeatKernelContinuous s hs).continuous.comp
    (continuous_const.prodMk continuous_id)).smul (continuous_physicalHeatVector ht)
  have hBi : Integrable B := hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v := V (∫ b, B b)
  change ⟪physicalHeatVector (add_pos hs ht) x,V (physicalHeatVector (add_pos hs ht) y)⟫_ℂ = _
  rw [← physicalHeatVector_integral_smul hs ht x, ← physicalHeatVector_integral_smul hs ht y]
  change ⟪∫ a, A a, v⟫_ℂ = _
  have hConj : (∫ a, conj ⟪v,A a⟫_ℂ) = conj (∫ a, ⟪v,A a⟫_ℂ) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hAi.const_inner v)
  rw [← inner_conj_symm (𝕜 := ℂ) (∫ a, A a) v, ← integral_inner (𝕜 := ℂ) hAi v, ← hConj]
  apply integral_congr_ae
  refine Eventually.of_forall fun a ↦ ?_
  change conj ⟪v,A a⟫_ℂ = _
  rw [inner_conj_symm]
  change ⟪A a,V (∫ b, B b)⟫_ℂ = _
  have hVB : Integrable (fun b ↦ V (B b)) :=
    (V.continuous.comp hB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← V.integral_comp_comm hBi, ← integral_inner (𝕜 := ℂ) hVB]
  apply integral_congr_ae
  refine Eventually.of_forall fun b ↦ ?_
  change ⟪torusHeatKernel L s (x,a) • physicalHeatVector ht a,
    V (torusHeatKernel L s (y,b) • physicalHeatVector ht b)⟫_ℂ = _
  rw [map_smul, inner_smul_left, inner_smul_right]
  change conj (torusHeatKernel L s (x,a)) * (torusHeatKernel L s (y,b) * _) = _
  have hReal : conj (torusHeatKernel L s (x,a)) = torusHeatKernel L s (x,a) := by
    unfold torusHeatKernel
    exact Complex.conj_ofReal _
  rw [hReal]
  exact (mul_assoc _ _ _).symm

section Cumulant

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]

set_option maxHeartbeats 1400000 in
theorem physicalHeatCumulant_resmooth {s t M : ℝ} (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i f, Measurable (fun ω ↦ V i ω f))
    (hBound : ∀ i ω, ‖V i ω‖ ≤ M) (x : I × Bool → UnitTorus) :
    physicalHeatCumulant P (add_pos hs ht) V x = ∫ y : I → UnitTorus × UnitTorus,
      (∏ i, torusHeatKernel 1 s (x (i,false),(y i).1) * torusHeatKernel 1 s (x (i,true),(y i).2)) *
        physicalHeatCumulant P ht V (fun i ↦ if i.2 then (y i.1).2 else (y i.1).1) := by
  classical
  let Z := UnitTorus × UnitTorus
  let μ : I → Measure Z := fun _ ↦ volume
  let Y (i : I) (y : Z) := torusHeatKernel 1 s (x (i,false),y.1) * torusHeatKernel 1 s (x (i,true),y.2)
  let F (i : I) (y : Z) (ω : Ω) := physicalHeatSmoothedKernel ht (V i ω) y
  let X (i : I) (y : Z) (ω : Ω) := Y i y * F i y ω
  have hY (i : I) : Continuous (Y i) :=
    (((physicalHeatKernelContinuous s hs).continuous).comp (continuous_const.prodMk continuous_fst)).mul
    (((physicalHeatKernelContinuous s hs).continuous).comp (continuous_const.prodMk continuous_snd))
  have hX (i : I) : Measurable (uncurry (X i)) :=
    ((hY i).measurable.comp measurable_fst).mul (measurable_physicalHeatKernelField ht (V i) (hV i))
  obtain ⟨A,hA⟩ := (isCompact_range (continuous_physicalHeatVector (L := 1) ht).norm).bddAbove
  have hAx (y : UnitTorus) : ‖physicalHeatVector ht y‖ ≤ A := hA (mem_range_self y)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hAx 0)
  have hYB (i : I) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖Y i y‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_range (hY i).norm).bddAbove
    refine ⟨B,(norm_nonneg (Y i (0,0))).trans (hB (mem_range_self (0,0))),?_⟩
    exact fun y ↦ hB (mem_range_self y)
  choose B hB hBy using hYB
  have hXb (i : I) (y : Z) (ω : Ω) : ‖X i y ω‖ ≤ B i * (A * M * A) := by
    rw [show X i y ω = Y i y * F i y ω from rfl, norm_mul, mul_assoc A M A]
    apply mul_le_mul (hBy i y) _ (norm_nonneg _) (hB i)
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul (hAx y.1) (((V i ω).le_opNorm _).trans
        (mul_le_mul (hBound i ω) (hAx y.2) (norm_nonneg _) hM)) (norm_nonneg _) hA₀)
  have hProduct (p : Setoid I) (b : Quotient p) := integrable_product_under_power_envelope (P := P)
    (fun i : UVDependentBlock p b ↦ μ i.1) (fun i ↦ X i.1) (fun i ↦ hX i.1) (fun _ ↦ 1)
    (fun n ↦ integrable_const ((1 : ℝ) ^ n)) (fun i ↦ B i.1 * (A * M * A)) (fun _ ↦ 0)
    (fun i y ω ↦ by simpa only [one_pow, mul_one] using hXb i.1 y ω)
  have hEq := uvOrderedCumulant_integral_product (P := P) μ X hProduct
  have hPair (i : I) (ω : Ω) : (∫ y, X i y ω ∂μ i) =
      physicalHeatSmoothedKernel (add_pos hs ht) (V i ω) (x (i,false),x (i,true)) := by
    have hC : Continuous (fun y : Z ↦ X i y ω) := (hY i).mul (continuous_physicalHeatSmoothedKernel ht _)
    have hXi : Integrable (fun y : Z ↦ X i y ω) volume :=
      hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ y : Z, X i y ω) = _
    rw [Measure.volume_eq_prod] at hXi ⊢
    rw [integral_prod _ hXi]
    exact (physicalHeatSmoothedKernel_integral_endpoints hs ht (V i ω) _ _).symm
  rw [show (fun i ω ↦ ∫ y, X i y ω ∂μ i) = fun i ω ↦
    physicalHeatSmoothedKernel (add_pos hs ht) (V i ω) (x (i,false),x (i,true)) from funext fun i ↦ funext (hPair i)] at hEq
  rw [physicalHeatCumulant, ← hEq, ← volume_pi]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  change uvOrderedCumulant P (fun i ω ↦ Y i (y i) * F i (y i) ω) = _
  rw [uvOrderedCumulant_mul_slots]
  simp only [physicalHeatCumulant, Bool.false_eq_true, if_false, if_true]
  rfl

private def physicalEndpointPairing (I : Type*) : (I → UnitTorus × UnitTorus) ≃ᵐ (I × Bool → UnitTorus) where
  toFun y i := if i.2 then (y i.1).2 else (y i.1).1
  invFun x i := (x (i,false),x (i,true))
  left_inv y := by funext i; rfl
  right_inv x := by funext i; rcases i with ⟨i,b⟩; cases b <;> rfl
  measurable_toFun := measurable_pi_lambda _ fun ⟨i,b⟩ ↦ by
    cases b
    · exact measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_snd.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda _ fun i ↦
    (measurable_pi_apply (i,false)).prodMk (measurable_pi_apply (i,true))

private theorem measurePreserving_physicalEndpointPairing :
    MeasurePreserving (physicalEndpointPairing I) volume volume := by
  refine ⟨(physicalEndpointPairing I).measurable,?_⟩
  conv_rhs => rw [volume_pi]
  apply Eq.symm
  apply Measure.pi_eq
  intro S hS
  let R (i : I) := S (i,false) ×ˢ S (i,true)
  have hR (i : I) : MeasurableSet (R i) := (hS (i,false)).prod (hS (i,true))
  have hbox : (physicalEndpointPairing I) ⁻¹' (univ.pi S) = univ.pi R := by
    ext y
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, R, mem_prod]
    constructor
    · intro hy i
      exact ⟨hy (i,false),hy (i,true)⟩
    · rintro hy ⟨i,b⟩
      cases b
      · exact (hy i).1
      · exact (hy i).2
  rw [Measure.map_apply (physicalEndpointPairing I).measurable (MeasurableSet.pi countable_univ fun i _ ↦ hS i),
    hbox, volume_pi, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (volume : Measure (UnitTorus × UnitTorus)) (S (i,false) ×ˢ S (i,true)) = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Fintype.prod_bool, mul_comm]

set_option maxHeartbeats 1300000 in
theorem physicalHeatCumulant_resmooth_endpoints {s t M : ℝ} {n : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i f, Measurable (fun ω ↦ V i ω f))
    (hBound : ∀ i ω, ‖V i ω‖ ≤ M) (e : (I × Bool) ≃ Fin n) (x : Fin n → UnitTorus) :
    physicalHeatCumulant P (add_pos hs ht) V (x ∘ e) =
      compactEndpointSmoothing4 1 s (fun y ↦ physicalHeatCumulant P ht V (y ∘ e)) x := by
  classical
  let E := (physicalEndpointPairing I).trans (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ UnitTorus) e)
  have hE : MeasurePreserving E volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ UnitTorus) e).comp
      measurePreserving_physicalEndpointPairing
  rw [physicalHeatCumulant_resmooth P hs ht hM V hV hBound, compactEndpointSmoothing4, ← hE.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  have hTuple : E y ∘ e = physicalEndpointPairing I y := by
    funext j
    simp only [E, Function.comp_apply, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  change ((∏ i, torusHeatKernel 1 s (x (e (i,false)),(y i).1) * torusHeatKernel 1 s (x (e (i,true)),(y i).2)) *
    physicalHeatCumulant P ht V (physicalEndpointPairing I y)) =
    (∏ j, (compactTorusHeat4 1 s (x j - E y j) : ℂ)) * physicalHeatCumulant P ht V (E y ∘ e)
  rw [hTuple]
  congr 1
  let G (j : Fin n) := (compactTorusHeat4 1 s (x j - E y j) : ℂ)
  change _ = ∏ j, G j
  rw [← e.prod_comp G, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.prod_bool]
  have hLeft : E y (e (i,false)) = (y i).1 := congrFun hTuple (i,false)
  have hRight : E y (e (i,true)) = (y i).2 := congrFun hTuple (i,true)
  simp only [G, hLeft, hRight, torusHeatKernel, mul_comm]

set_option maxHeartbeats 1200000 in
theorem physicalRelativeCumulant_resmooth {s t M : ℝ} {n : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M)
    (V : I → Ω → UnitTorusOperator) (hV : ∀ i f, Measurable (fun ω ↦ V i ω f))
    (hBound : ∀ i ω, ‖V i ω‖ ≤ M) (e : (I × Bool) ≃ Fin (n + 1))
    (hStationary : ∀ a x, physicalHeatCumulant P ht V ((a + ·) ∘ x) = physicalHeatCumulant P ht V x)
    (x : Fin n → UnitTorus) :
    physicalRelativeCumulant P (add_pos hs ht) V e x =
      ∫ y : Fin n → UnitTorus, (compactDiagonalProfile4 1 s (x - y) : ℂ) * physicalRelativeCumulant P ht V e y := by
  let F := physicalRelativeCumulant P ht V e
  have hF (y : Fin (n + 1) → UnitTorus) : physicalHeatCumulant P ht V (y ∘ e) =
      F (fun j ↦ y j.succ - y 0) := by
    change physicalHeatCumulant P ht V (y ∘ e) =
      physicalHeatCumulant P ht V (Fin.cons 0 (fun j ↦ y j.succ - y 0) ∘ e)
    rw [← hStationary (-y 0) (y ∘ e)]
    congr 1
    have hTuple (i : Fin (n + 1)) : -(y 0) + y i =
        Fin.cons (α := fun _ ↦ UnitTorus) 0 (fun j : Fin n ↦ y j.succ - y 0) i := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp only [Fin.cons_succ, sub_eq_add_neg, add_comm]
    exact funext fun j ↦ hTuple (e j)
  obtain ⟨hMeas, B, hB⟩ := physicalRelativeCumulant_measurable_bounded P ht hM V e hV hBound
  rw [physicalRelativeCumulant, physicalHeatCumulant_resmooth_endpoints P hs ht hM V hV hBound e,
    show (fun y ↦ physicalHeatCumulant P ht V (y ∘ e)) = _ from funext hF]
  exact compactEndpointSmoothing4_relative_profile 1 hs F hMeas hB x

end Cumulant

end FixedMass
