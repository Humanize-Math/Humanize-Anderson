import Critical.StayPhysical
import Critical.StayMultiplier

/-!
# Fourier variances and second moments of the two correctors

Nonnegative integration permits a finite-subset criterion for the
weighted variance sum. No vector integrability or independence between
the first and second sources is required.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F U : Ω → UnitTorusL2} {B C : Grid 4 → ℝ} {A : ℝ}

structure Variance (Q : ProbabilityMeasure Ω) (F : Ω → UnitTorusL2)
    (B : Grid 4 → ℝ) : Prop where
  integrable : ∀ k, Integrable (fun x => ‖(torusOperatorFourierBasis 1).repr (F x) k‖^2)
    (Q : Measure Ω)
  bound : ∀ k, (∫ x, ‖(torusOperatorFourierBasis 1).repr (F x) k‖^2 ∂(Q : Measure Ω)) ≤ B k

private theorem second_of_series {f : Grid 4 → Ω → ℝ}
    (hi : ∀ j, Integrable (f j) (Q : Measure Ω)) (hn : ∀ j x, 0 ≤ f j x)
    (hs : ∀ x, HasSum (fun j => f j x) (‖F x‖^2))
    (hb : ∀ t : Finset (Grid 4), (∑ j ∈ t, ∫ x, f j x ∂(Q : Measure Ω)) ≤ A) :
    Second (Q : Measure Ω) F A := by
  have hp (j) : 0 ≤ ∫ x, f j x ∂(Q : Measure Ω) := integral_nonneg (hn j)
  have hsum : Summable (fun j => ∫ x, f j x ∂(Q : Measure Ω)) :=
    summable_of_sum_le hp hb
  have he (x) : (∑' j, ENNReal.ofReal (f j x)) = ENNReal.ofReal (‖F x‖^2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hn j x) (hs x).summable,(hs x).tsum_eq]
  have hm (j) := (hi j).aemeasurable.ennreal_ofReal
  have ha := (AEMeasurable.ennreal_tsum hm).ennreal_toReal
  simp_rw [he,ENNReal.toReal_ofReal (sq_nonneg _)] at ha
  have ht : (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂(Q : Measure Ω)) =
      ENNReal.ofReal (∑' j, ∫ x, f j x ∂(Q : Measure Ω)) := by
    simp_rw [← he]
    rw [lintegral_tsum hm,ENNReal.ofReal_tsum_of_nonneg hp hsum]
    exact tsum_congr fun j =>
      (ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hn j))).symm
  have hF : Integrable (fun x => ‖F x‖^2) (Q : Measure Ω) := by
    refine ⟨ha.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (.of_forall fun x => sq_nonneg ‖F x‖)).mpr ?_⟩
    rw [ht]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF,?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hF (.of_forall fun x => sq_nonneg ‖F x‖)
  rw [ht] at heq
  exact ((ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp heq.le).trans
    (hsum.tsum_le_of_sum_le hb)

theorem Variance.multiplier (h : Variance Q F B)
    (T : UnitTorusOperator) (b : Grid 4 → ℝ)
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (b k:ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t, (b j)^2 * B j) ≤ A) :
    Second (Q : Measure Ω) (fun x => T (F x)) A := by
  let e := (torusOperatorFourierBasis 1).repr
  let f (k : Grid 4) (x : Ω) := (b k)^2 * ‖e (F x) k‖^2
  refine second_of_series (f := f) (fun k => (h.integrable k).const_mul _) (fun k x =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ?_
  · intro x
    have hs : HasSum (fun k : Grid 4 => ‖e (T (F x)) k‖^2) (‖T (F x)‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
        lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (e (T (F x)))
    apply hs.congr_fun
    intro k
    simp only [f,e,ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  · intro t
    refine (Finset.sum_le_sum fun j _ => ?_).trans (ha t)
    unfold f
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.bound j) (sq_nonneg _)

theorem Variance.add (h : Variance Q F B) (h' : Variance Q U C)
    (mf : Measurable F) (mu : Measurable U) :
    Variance Q (fun x => F x + U x) (fun k => 2 * B k + 2 * C k) := by
  let e := (torusOperatorFourierBasis 1).repr
  let f (k : Grid 4) (x : Ω) := ‖e (F x + U x) k‖^2
  let a (k : Grid 4) (x : Ω) := 2*‖e (F x) k‖^2 + 2*‖e (U x) k‖^2
  have hi (k) : Integrable (a k) (Q : Measure Ω) :=
    ((h.integrable k).const_mul _).add ((h'.integrable k).const_mul _)
  have he (k x) : f k x ≤ a k x := by
    unfold f a
    rw [map_add,lp.coeFn_add,Pi.add_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖e (F x) k‖-‖e (U x) k‖)]
  have hf (k) : Integrable (f k) (Q : Measure Ω) := by
    have hm : Measurable (f k) := by
      have hc : Continuous (fun v : UnitTorusL2 => e v k) := by
        simp only [e,HilbertBasis.repr_apply_apply]
        exact continuous_const.inner continuous_id
      exact (hc.measurable.comp (mf.add mu)).norm.pow_const 2
    exact (hi k).mono' hm.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ f k x from sq_nonneg _)]
      exact he k x)
  refine ⟨hf,fun k => (integral_mono (hf k) (hi k) (he k)).trans ?_⟩
  unfold a e
  rw [integral_add ((h.integrable k).const_mul _) ((h'.integrable k).const_mul _),
    integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.bound k) (by norm_num))
    (mul_le_mul_of_nonneg_left (h'.bound k) (by norm_num))

namespace Source
variable {d : Modes.Sample Ω} {S g : ℝ} (a : Source Q d S) (hg : 0 < g) (hs : 0 < S)

include hg hs
private theorem contact_time :
    RealAxis.HeatSymbol.time (-Real.log (Real.sqrt S/g)) = S/g^2 := by
  rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (by positivity),div_pow,Real.sq_sqrt hs.le]

theorem kernel_repr (u : UnitTorusL2) (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.kernel g u) j =
      (greenSymbol a.G S g j : ℂ) * (torusOperatorFourierBasis 1).repr u j := by
  rw [kernel,J_repr,contact_time hg hs,Real.sq_sqrt hs.le,greenSymbol,
    div_eq_inv_mul (cutoffGreenSymbol _ _) S]

theorem heat_repr (u : UnitTorusL2) (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.heat g u) j =
      (heatSymbol a.G S g j : ℂ) * (torusOperatorFourierBasis 1).repr u j := by
  rw [heat,P_repr,contact_time hg hs,heatSymbol]

theorem green_second (h : Variance Q F B)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t, (greenSymbol a.G S g j)^2 * B j) ≤ A) :
    Second (Q : Measure Ω) (fun x => a.kernel g (F x)) A :=
  h.multiplier _ _ (a.kernel_repr hg hs) ha

theorem heat_second (h : Variance Q F B)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t, (heatSymbol a.G S g j)^2 * B j) ≤ A) :
    Second (Q : Measure Ω) (fun x => a.heat g (F x)) A :=
  h.multiplier _ _ (a.heat_repr hg hs) ha

theorem first_second (k : Grid 4) (hw : Variance Q (fun x => a.W x (torusOperatorMode 1 k)) B)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t, (greenSymbol a.G S g j)^2 * B j) ≤ A) :
    Second (Q : Measure Ω) (a.p₁ g k) A :=
  a.green_second hg hs hw ha

theorem second_second (k : Grid 4) (hy : Variance Q (a.y g k) C)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t, (greenSymbol a.G S g j)^2 * C j) ≤ A) :
    Second (Q : Measure Ω) (a.p₂ g k) A :=
  a.green_second hg hs hy ha

theorem tail_second (k : Grid 4) (hw : Variance Q (fun x => a.W x (torusOperatorMode 1 k)) B)
    (hy : Variance Q (a.y g k) C)
    (ha : ∀ t : Finset (Grid 4), (∑ j ∈ t,
      (heatSymbol a.G S g j)^2 * (2*B j + 2*C j)) ≤ A) :
    Second (Q : Measure Ω) (a.tail g k) A :=
  a.heat_second hg hs (hw.add hy (a.W_apply measurable_const) (a.my g k)) ha

end Source
end Critical.Stay
