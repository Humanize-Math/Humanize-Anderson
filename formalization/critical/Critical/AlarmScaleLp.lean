import Critical.AlarmScalePoints
import Critical.AlarmScaleConnector
import Critical.JointOffRoughTail

/-! A rough-kernel tail bound at one heat time gives both the
ordinary and the quadratic velocity slot moments at that same time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set Modes OffBall
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance scaleLpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {n : ℕ} {V D : Z → UnitTorusOperator} {x H K A b c : ℝ}

theorem lp_product {X Y : Z → ℝ} (hn : 0 < n) (_ha : 0 ≤ A)
    (hx : Measurable X) (hy : Measurable Y) (hx₀ : ∀ z, 0 ≤ X z) (hy₀ : ∀ z, 0 ≤ Y z)
    (hi : Integrable (fun z => X z^(2*n)) μ) (hj : Integrable (fun z => Y z^(2*n)) μ)
    (hp : (∫ z, X z^(2*n) ∂μ) ≤ A^(2*n)) (hq : (∫ z, Y z^(2*n) ∂μ) ≤ A^(2*n)) :
    eLpNorm (fun z => X z*Y z) n μ ≤ ENNReal.ofReal (A^2) := by
  let G (z) := (X z^(2*n)+Y z^(2*n))/2
  have hG : Integrable G μ := (hi.add hj).div_const _
  have hs (z) : (X z*Y z)^n ≤ G z := by
    unfold G
    rw [mul_pow,mul_comm 2 n,pow_mul,pow_mul]
    linarith only [sq_nonneg (X z^n-Y z^n)]
  have he : Integrable (fun z => (X z*Y z)^n) μ := by
    refine hG.mono' ((hx.mul hy).pow_const n).aestronglyMeasurable (.of_forall ?_)
    intro z
    rw [Real.norm_of_nonneg (pow_nonneg (mul_nonneg (hx₀ z) (hy₀ z)) n)]
    exact hs z
  refine (eLpNorm_nonneg_nat_le_iff μ (fun z => mul_nonneg (hx₀ z) (hy₀ z))
    (sq_nonneg _) hn he).mpr ((integral_mono he hG hs).trans ?_)
  unfold G
  rw [integral_div,integral_add hi hj,← pow_mul]
  linarith only [hp,hq]

theorem lp_of_scaled {X : Z → ℂ} {Y : Z → ℝ} (hK : 0 ≤ K) (_hA : 0 ≤ A)
    (hu : ∀ z, 0 ≤ Y z) (hr : ∀ z, (Real.exp x)^6*‖X z‖ ≤ K*Y z)
    (h : eLpNorm Y n μ ≤ ENNReal.ofReal A) :
    eLpNorm X n μ ≤ ENNReal.ofReal (K*A/(Real.exp x)^6) := by
  have he (z) : ‖X z‖ ≤ K/(Real.exp x)^6*‖Y z‖ := by
    rw [Real.norm_of_nonneg (hu z),div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact hr z
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) _).trans ?_
  rw [← div_mul_eq_mul_div,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left' h _

theorem slot_raw (V : UnitTorusOperator)
    (hr : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f))
    (x : ℝ) (u v : UnitTorus) :
    ‖physicalHeatSmoothedKernel (peeling x) V (u,v)‖ =
      |OffBall.Source.raw (peeling x) V (u,v)| := by
  have he := physicalHeatSmoothedKernel_real_of_conjugation (peeling x) V hr u v
  rw [← he,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem slot_meas (hm : ∀ f, Measurable fun z => V z f) (x : ℝ) (u : Pair) :
    Measurable (windowSlot V x u) :=
  by
    have hc : Continuous (fun v : UnitTorusL2 => ⟪physicalHeatVector (peeling x) u.1,v⟫_ℂ) :=
      continuous_const.inner continuous_id
    exact hc.measurable.comp (hm (physicalHeatVector (peeling x) u.2))

theorem row_height (hk : 0 ≤ K) (hA : 0 ≤ A) (hn : 0 < n)
    (hm : ∀ f, Measurable fun z => V z f)
    (hx : ∀ u v z, (Real.exp x)^6*‖windowSlot V x (u,v) z‖ ≤
      OffBall.Source.row (peeling x) (Real.exp x) K (V z) u)
    (hb : ∀ u, let Y (z) := OffBall.Source.row (peeling x) (Real.exp x) K (V z) u
      Integrable (fun z => Y z^n) μ ∧ (∫ z, Y z^n ∂μ) ≤ A^n) : SlotBound μ V x n A := by
  refine ⟨hA,slot_meas hm x,?_⟩
  rintro ⟨u,v⟩
  have hu (z) := OffBall.Source.row_nonneg (peeling x) (Real.exp_pos x) hk (V z) u
  have hi := (eLpNorm_nonneg_nat_le_iff μ hu hA hn (hb u).1).mpr (hb u).2
  rw [← one_mul A]
  refine lp_of_scaled zero_le_one hA hu ?_ hi
  intro z
  rw [one_mul]
  exact hx u v z

end Critical.Shield.Alarm.Mass.Force
