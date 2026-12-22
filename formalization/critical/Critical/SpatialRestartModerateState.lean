import Critical.SpatialRestartModerateGaussian
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance moderateStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderateStateSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)



open Stay.Source.Moderate

variable {s : ℝ} (hs : 0 < s) (hS : y.S = s^2)

include hs hS ha

theorem weighted_operator {ω : UnitTorus → ℝ} (hω : Moderate.Lipschitz s ω)
    {A : ℝ} (hA : 0 ≤ A) (f : UnitTorusL2) (hf : (A,y.eighthOperator f) ∈ Moderate.weighted ω) :
    (A*Moderate.gain^32,y.quarterOperator (y.a.shortGreen y.s f)) ∈ Moderate.weighted ω := by
  obtain ⟨v,hv,heq⟩ := Moderate.ranks_remainder G hG
  have hc : Fintype.card (Fin 4 × Fin 4 × Bool) = 32 := by simp
  rw [← hc]
  apply Moderate.rank_contraction hs hω (y.S/4) (div_nonneg y.positive.le (by norm_num))
    (by rw [hS]) v hv hA hf
  intro k
  rw [y.reduced_repr,y.eighth_repr,← mul_assoc,← Complex.ofReal_mul,← heq k,ha]
  have he : freeHeatSymbol (y.S/4)
      (matrixSymbol G k - (1-8*(1/16))*squareSum (periodicFrequency 1 k)) *
      freeHeatSymbol (y.S/8) (frequency k) = freeHeatSymbol (y.S/4) (matrixSymbol G k) := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    change -(y.S/4)*(matrixSymbol G k-(1-8*(1/16))*squareSum (periodicFrequency 1 k))+
      -(y.S/8)*squareSum (periodicFrequency 1 k) = _
    ring
  rw [he]
  rfl


theorem weighted_inner {ω : UnitTorus → ℝ} (hω : Moderate.Lipschitz s ω)
    (hcω : Continuous ω) (f : UnitTorusL2) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, ‖⟪physicalHeatVector y.eighth x,f⟫_ℂ‖ ≤ A*Real.exp (ω x)) (z : UnitTorus) :
    ‖⟪y.reducedVector z,f⟫_ℂ‖ ≤ A*Moderate.gain^32*Real.exp (ω z) := by
  have he : ⇑(y.eighthOperator f) =ᵐ[(volume : Measure UnitTorus)]
      (fun x => ⟪physicalHeatVector y.eighth x,f⟫_ℂ) :=
    physicalHeat_apply_eventuallyEq_inner _ _
  have hm := y.weighted_operator hG ha hs hS hω hA f (by
    filter_upwards [he] with x hx
    rw [hx]
    exact hf x)
  have hc : Continuous y.quarterVector :=
    (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  let v := y.a.shortGreen y.s f
  let B (x : UnitTorus) := A*Moderate.gain^32*Real.exp (ω x)
  have hb : Continuous B := continuous_const.mul (Real.continuous_exp.comp hcω)
  have hv : (fun x => max ‖⟪y.quarterVector x,v⟫_ℂ‖ (B x)) =ᵐ[(volume : Measure UnitTorus)] B := by
    filter_upwards [y.quarter_inner v,hm] with x hx hi
    rw [hx,max_eq_right hi]
  rw [reducedVector,y.a.sym_short]
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq hv
    ((hc.inner continuous_const).norm.max hb) hb) z)

theorem weighted_kernel {ω : UnitTorus → UnitTorus → ℝ}
    (hω : ∀ u, Moderate.Lipschitz s (ω u)) (hω' : ∀ v, Moderate.Lipschitz s (fun u => ω u v))
    (hc : ∀ u, Continuous (ω u)) (hc' : ∀ v, Continuous (fun u => ω u v))
    {A : ℝ} (hA : 0 ≤ A) (z : Ω)
    (hp : ∀ u v, s^6*‖physicalHeatSmoothedKernel y.eighth (y.field z) (u,v)‖ ≤ A*Real.exp (ω u v))
    (x v : UnitTorus) :
    s^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (x,v)‖ ≤ A*Moderate.gain^64*Real.exp (ω x v) := by
  have hn := y.positive
  have hp₀ : 0 ≤ A/s^6 := by positivity
  have heq (u v : UnitTorusL2) :
      ‖⟪u,y.field z v⟫_ℂ‖ = ‖⟪v,y.field z u⟫_ℂ‖ := by
    conv_rhs => rw [← Complex.norm_conj,inner_conj_symm,y.field_symmetric]
  have hu (u : UnitTorus) : ‖⟪physicalHeatVector y.eighth u,y.field z (y.reducedVector v)⟫_ℂ‖ ≤
      A/s^6*Moderate.gain^32*Real.exp (ω u v) := by
    rw [heq]
    apply y.weighted_inner hG ha hs hS (hω u) (hc u) _ hp₀
    intro w
    rw [heq,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact hp u w
  have hz := y.weighted_inner hG ha hs hS (hω' v) (hc' v) _
    (mul_nonneg hp₀ (pow_nonneg gain_pos.le 32)) hu x
  rw [y.quarter_field,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn.le,
    ← mul_assoc (s^4) y.S,show s^4*y.S = s^6 by rw [hS]; ring]
  refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ s^6)).trans_eq ?_
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
