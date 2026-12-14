import FixedMass.PhysicalMarkedFlowKernel
import FixedMass.PhysicalMarkedMixedLocalProduct
import FixedMass.PhysicalHeatKernelUniformComparison
import FixedMass.PhysicalHeatMarkedKernelUniformComparison

/-! Locality and separated-endpoint decay of the actual mixed continuous
marked source in v9, §4.4. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem scale_inverse_power_abs_le {r a D E : ℝ} (hr : 0 < r) (k : ℕ)
    (h : |a| ≤ D*r⁻¹^k*E) : |r^k*a| ≤ D*E := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le _)).trans_eq ?_
  have hInv : r^k*r⁻¹^k = 1 := by rw [← mul_pow,mul_inv_cancel₀ hr.ne',one_pow]
  calc
    _ = D*(r^k*r⁻¹^k)*E := by ring
    _ = _ := by rw [hInv,mul_one]

private theorem physicalMarkedFlowKernel_eq_scaled_mixed_integrals {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (V J : UnitTorusOperator) (x y : UnitTorus) :
    let a (x y : UnitTorus) := r^6*(physicalHeatSmoothedKernel ht V (x,y)).re
    let j (x y : UnitTorus) := r^4*(physicalHeatSmoothedKernel ht J (x,y)).re
    let b (x y : UnitTorus) := r^2*physicalNonlinearInnerHeatKernel m r α x y
    r^12*physicalMarkedFlowKernel ht m r α V J x y =
      physicalMixedKernelIntegral j b a x y+physicalMixedKernelIntegral a b j x y := by
  intro a j b
  rw [physicalMarkedFlowKernel,mul_add]
  congr 1 <;> unfold physicalMixedMarkedFlowTerm physicalMixedKernelIntegral <;>
    rw [← integral_const_mul] <;> congr 1 <;> funext p <;> dsimp only [a,j,b] <;> ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_physicalMarkedFlowKernel_decay_and_locality {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r R : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r), r ≤ 1/2 → 2*Real.pi*r ≤ 1 →
      4*(α*r^2) ≤ 1 → r ≤ R/(32*Real.pi) → ∀ (z : UnitTorus)
      (U U' : ScreeningPotentialSection Ω) (ω ω' : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (U'.operator ω') →
      (∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall z R → U'.value (ω',w) = U.value (ω,w)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := physicalMarkedFlowKernel ht m r α (effectivePotential K (U.operator ω)) (effectiveMarked K (U.operator ω))
      let F' := physicalMarkedFlowKernel ht m r α (effectivePotential K (U'.operator ω')) (effectiveMarked K (U'.operator ω'))
      ∀ x y, r^4*|F x y| ≤ B*Real.exp (-γ*(dist x y/r)) ∧
        (dist x z ≤ r/2 → r^4*|F x y-F' x y| ≤
          B*Real.exp (-γ*(R/r))*Real.exp (-γ*(dist x y/r))) := by
  obtain ⟨A,a,hA,ha,hVA⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨J,j,hJ,hj,hJA⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨A',a',hA',ha',hVL⟩ := exists_physicalHeatSmoothedKernel_comparison_uniform hm hδ hα
  obtain ⟨J',j',hJ',hj',hJL⟩ := exists_physicalHeatSmoothedMarkedKernel_comparison_uniform hm hδ hα
  obtain ⟨D,hD,hHeat⟩ := exists_physicalNonlinearInnerHeatKernel_exponential_le hm hα.le hα'
  let C := max (max A J) (max A' J')
  let θ := min 1 (min (min a j) (min a' j'))
  have hC : 0 ≤ C := hA.trans ((le_max_left A J).trans (le_max_left _ _))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (lt_min ha hj) (lt_min ha' hj'))
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθa : θ ≤ a := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθj : θ ≤ j := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθa' : θ ≤ a' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθj' : θ ≤ j' := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let κ := min (θ/4) (θ/(128*Real.pi))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ₄ : κ ≤ θ/4 := min_le_left _ _
  have hκR : κ ≤ θ/(128*Real.pi) := min_le_right _ _
  obtain ⟨M,hM,hGlobal⟩ := exists_physicalMixedKernelIntegral_decay_of_factored hθ
  obtain ⟨N,hN,hLocal⟩ := exists_physicalMixedKernelIntegral_locality_of_factored hθ
  let G := 2*C^2*D*M
  let L := 8*C^2*D*N
  let B := max G L
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hB : 0 ≤ B := hG.trans (le_max_left _ _)
  refine ⟨B,κ,hB,hκ,?_⟩
  intro Ω _ r R _ hr hrHalf hrπ hTime hRadius z U U' ω ω' hGap hGap' hAgree K ht F F' x y
  have hr₁ : r ≤ 1 := hrHalf.trans (by norm_num)
  let R' := R/(32*Real.pi)
  have hR' : 0 ≤ R' := hr.le.trans hRadius
  have hR : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 hR'
    simpa only [zero_mul] using h
  have hR'R : R' ≤ R := (div_le_iff₀ (by positivity)).2
    (le_mul_of_one_le_right hR (by linarith only [Real.two_le_pi]))
  let V := effectivePotential K (U.operator ω)
  let V' := effectivePotential K (U'.operator ω')
  let W := effectiveMarked K (U.operator ω)
  let W' := effectiveMarked K (U'.operator ω')
  let v (T : UnitTorusOperator) (x y : UnitTorus) := r^6*(physicalHeatSmoothedKernel ht T (x,y)).re
  let w (T : UnitTorusOperator) (x y : UnitTorus) := r^4*(physicalHeatSmoothedKernel ht T (x,y)).re
  let b (x y : UnitTorus) := r^2*physicalNonlinearInnerHeatKernel m r α x y
  let e (s : ℝ) := Real.exp (-θ*s)
  have hScale {k : ℕ} {a₁ C₁ γ₁ s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
      (hC₁ : C₁ ≤ C) (hγ₁ : θ ≤ γ₁) (h : |a₁| ≤ C₁*r⁻¹^k*Real.exp (-γ₁*s')) :
      |r^k*a₁| ≤ C*e s := by
    have hE := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_neg hγ₁) (hs.trans hss)).trans
      (mul_le_mul_of_nonpos_left hss (neg_nonpos.mpr hθ.le)))
    exact (scale_inverse_power_abs_le hr k h).trans (mul_le_mul hC₁ hE (Real.exp_nonneg _) hC)
  have hv (x y : UnitTorus) : |v V x y| ≤ C*e (dist x y/r) :=
    hScale (div_nonneg dist_nonneg hr.le) le_rfl ((le_max_left A J).trans (le_max_left _ _)) hθa
      ((Complex.abs_re_le_norm _).trans (hVA hr hr₁ hrπ hTime U ω hGap x y))
  have hv' (x y : UnitTorus) : |v V' x y| ≤ C*e (dist x y/r) :=
    hScale (div_nonneg dist_nonneg hr.le) le_rfl ((le_max_left A J).trans (le_max_left _ _)) hθa
      ((Complex.abs_re_le_norm _).trans (hVA hr hr₁ hrπ hTime U' ω' hGap' x y))
  have hw (x y : UnitTorus) : |w W x y| ≤ C*e (dist x y/r) :=
    hScale (div_nonneg dist_nonneg hr.le) le_rfl ((le_max_right A J).trans (le_max_left _ _)) hθj
      ((Complex.abs_re_le_norm _).trans (hJA hr hr₁ hrπ hTime U ω hGap x y))
  have hw' (x y : UnitTorus) : |w W' x y| ≤ C*e (dist x y/r) :=
    hScale (div_nonneg dist_nonneg hr.le) le_rfl ((le_max_right A J).trans (le_max_left _ _)) hθj
      ((Complex.abs_re_le_norm _).trans (hJA hr hr₁ hrπ hTime U' ω' hGap' x y))
  have hb (x y : UnitTorus) : |b x y| ≤ D*e (dist x y/r) := by
    refine (scale_inverse_power_abs_le hr 2 (hHeat hr hrHalf x y)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hD
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr hθ₁) (div_nonneg dist_nonneg hr.le : 0 ≤ dist x y/r)])
  have hVL' (x y : UnitTorus) (hx : dist x z ≤ R') (hy : dist y z ≤ R') :
      |v V x y-v V' x y| ≤ C*e (R'/r) := by
    dsimp only [v]
    rw [← mul_sub,← Complex.sub_re]
    exact hScale (div_nonneg hR' hr.le) (div_le_div_of_nonneg_right hR'R hr.le)
      ((le_max_left A' J').trans (le_max_right _ _)) hθa'
      ((Complex.abs_re_le_norm _).trans (hVL hr hr₁ hrπ hTime hRadius z x y hx hy U U' ω ω' hGap hGap' hAgree))
  have hJL' (x y : UnitTorus) (hx : dist x z ≤ R') (hy : dist y z ≤ R') :
      |w W x y-w W' x y| ≤ C*e (R'/r) := by
    dsimp only [w]
    rw [← mul_sub,← Complex.sub_re]
    exact hScale (div_nonneg hR' hr.le) (div_le_div_of_nonneg_right hR'R hr.le)
      ((le_max_right A' J').trans (le_max_right _ _)) hθj'
      ((Complex.abs_re_le_norm _).trans (hJL hr hr₁ hrπ hTime hRadius z x y hx hy U U' ω ω' hGap hGap' hAgree))
  have hvc (T : UnitTorusOperator) : Continuous (uncurry (v T)) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht T))
  have hwc (T : UnitTorusOperator) : Continuous (uncurry (w T)) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht T))
  have hbc : Continuous (uncurry b) := continuous_const.mul (continuous_physicalNonlinearInnerHeatKernel hr hα')
  let f := physicalMixedKernelIntegral (w W) b (v V) x y
  let g := physicalMixedKernelIntegral (v V) b (w W) x y
  let f' := physicalMixedKernelIntegral (w W') b (v V') x y
  let g' := physicalMixedKernelIntegral (v V') b (w W') x y
  have hEq : r^12*F x y = f+g := physicalMarkedFlowKernel_eq_scaled_mixed_integrals ht m r α V W x y
  have hEq' : r^12*F' x y = f'+g' := physicalMarkedFlowKernel_eq_scaled_mixed_integrals ht m r α V' W' x y
  have hPow (u : ℝ) : r^8*(r^4*|u|) = |r^12*u| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
    ring
  have hWide {t : ℝ} (ht₀ : 0 ≤ t) {s : ℝ} (hsκ : κ ≤ s) :
      Real.exp (-s*t) ≤ Real.exp (-κ*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hsκ) ht₀)
  constructor
  · have hf := hGlobal hr hC hD (w W) b (v V) (hwc W) hbc (hvc V) hw hb hv x y
    have hg := hGlobal hr hC hD (v V) b (w W) (hvc V) hbc (hwc W) hv hb hw x y
    apply le_of_mul_le_mul_left _ (pow_pos hr 8)
    rw [hPow,hEq]
    refine ((abs_add_le ..).trans (add_le_add hf hg)).trans ?_
    have h := hWide (t := dist x y/r) (div_nonneg dist_nonneg hr.le) (show κ ≤ θ/2 by linarith only [hκ₄,hθ])
    calc
      _ = r^8*(G*Real.exp (-(θ/2)*(dist x y/r))) := by dsimp only [G]; ring
      _ ≤ r^8*(B*Real.exp (-κ*(dist x y/r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left G L) h (Real.exp_nonneg _) hB) (by positivity)
  · intro hx
    have hx' : dist x z ≤ R'/2 := hx.trans (div_le_div_of_nonneg_right hRadius (by norm_num))
    have hf := hLocal hr hR' hC hD (w W) (w W') b (v V) (v V') z (hwc W) (hwc W') hbc
      (hvc V) (hvc V') hw hw' hb hv hv' hJL' hVL' x y hx'
    have hg := hLocal hr hR' hC hD (v V) (v V') b (w W) (w W') z (hvc V) (hvc V') hbc
      (hwc W) (hwc W') hv hv' hb hw hw' hVL' hJL' x y hx'
    apply le_of_mul_le_mul_left _ (pow_pos hr 8)
    rw [hPow,mul_sub,hEq,hEq',show f+g-(f'+g') = (f-f')+(g-g') by ring]
    refine ((abs_add_le ..).trans (add_le_add hf hg)).trans ?_
    have hRwide : Real.exp (-θ*(R'/(4*r))) ≤ Real.exp (-κ*(R/r)) := by
      have hEq : -θ*(R'/(4*r)) = -(θ/(128*Real.pi))*(R/r) := by
        dsimp only [R']
        rw [div_div,← mul_div_assoc,← neg_div,div_mul_div_comm]
        congr 1
        ring
      rw [hEq]
      exact hWide (div_nonneg hR hr.le) hκR
    have hDwide := hWide (t := dist x y/r) (div_nonneg dist_nonneg hr.le) (show κ ≤ (θ/2)/2 by linarith only [hκ₄])
    have hWeight := mul_le_mul hRwide hDwide (Real.exp_nonneg _) (Real.exp_nonneg _)
    calc
      _ = r^8*(L*(Real.exp (-θ*(R'/(4*r)))*Real.exp (-((θ/2)/2)*(dist x y/r)))) := by dsimp only [L]; ring
      _ ≤ r^8*(B*(Real.exp (-κ*(R/r))*Real.exp (-κ*(dist x y/r)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right G L) hWeight (by positivity) hB) (by positivity)
      _ = _ := by ring

end FixedMass
