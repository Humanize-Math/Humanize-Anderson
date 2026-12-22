import PaperAlignment.CommonPrescribedHeat

noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens Method.Vary.Lens.Annular
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (y : Exposure Z hₐ s δ) (hs : 0 < σ)
local notation "a₀" => matrixHeat Gₐ hₐ
local notation "F" => RealAxis.HeatSymbol.F a₀ s

private theorem tensorNorm {U V : Operator} {u w : ℝ} (hu : ‖U‖ ≤ u) (hw : ‖V‖ ≤ w) :
    ‖U * V‖ ≤ u*w :=
  (norm_mul_le _ _).trans (mul_le_mul hu hw (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem factor_norm (a : RealAxis.HeatSymbol) (s : ℝ) : ‖a.F s‖ ≤ 4/time s := by
  rw [← (exterior_pair a s).1]
  have hu : ‖(torusFourierHeat (L := 1) _ (Gauge.Shot.warm_pos (time_pos s)).le : Operator)‖ ≤ 1 :=
    torusFourierHeat_norm_le _ _
  exact (tensorNorm hu (exterior_norm a s)).trans_eq (one_mul _)

def raw (a : RealAxis.HeatSymbol) (s : ℝ) (V : Operator) :=
  -(a.F s * (V - a.shortGreen s)*a.F s)

def out {G : KineticMatrix} (h : matrixCube G (1/8)) (s σ : ℝ) (V : Operator) :=
  green (principal (matrixKinetic G h) - (Complex.I*(σ:ℂ)) • free.G) 0 (raw (matrixHeat G h) s V)

private theorem raw_smooth (a : RealAxis.HeatSymbol) (s : ℝ) (u : Operator) :
    ContDiffAt ℝ 1 (raw a s) u :=
  (((contDiffAt_const (c:=a.F s)).mul
    (contDiffAt_id.sub contDiffAt_const)).mul contDiffAt_const).neg

include hs
theorem outer_rule (z : Z) :
    IsUnit (denominator (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G)
      0 (raw a₀ s (y.resolved z))) ∧ y.model.atDamping σ z = out hₐ s σ (y.resolved z) := by
  apply Lens.normalized (y.model.atDamping_spec σ hs z)
  intro f
  rw [denominator,add_zero,sub_add_eq_add_sub]
  rfl

theorem outer_unit (z : Z) :
    IsUnit (denominator (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G)
      0 (raw a₀ s (y.resolved z))) := (y.outer_rule hs z).1

theorem outer_norm (z : Z) : ‖out hₐ s σ (y.resolved z)‖ ≤ σ⁻¹ := by
  rw [←(y.outer_rule hs z).2]
  exact y.model.atDamping_norm σ hs z

theorem outer_smooth (z : Z) : ContDiffAt ℝ 1 (out hₐ s σ) (y.resolved z) :=
  (smooth (outer_unit y hs z)).comp _ (raw_smooth _ _ _)

theorem outer_gap (z z' : Z) :
    ‖out hₐ s σ (y.resolved z) - out hₐ s σ (y.resolved z')‖ ≤
      ((σ⁻¹)^2*(4/time s)^2)*‖y.resolved z-y.resolved z'‖ := by
  have he := Annular.gap (outer_unit y hs z) (outer_unit y hs z')
  have hd : ‖raw a₀ s (y.resolved z')-raw a₀ s (y.resolved z)‖ ≤
      4/time s * ‖y.resolved z-y.resolved z'‖ * (4/time s) := by
    rw [raw,raw,neg_sub_neg,← sub_mul,← mul_sub,sub_sub_sub_cancel_right]
    exact tensorNorm (tensorNorm (factor_norm a₀ s) le_rfl) (factor_norm a₀ s)
  unfold out
  rw [he]
  refine (tensorNorm (tensorNorm (outer_norm y hs z) hd)
    (outer_norm y hs z')).trans_eq ?_
  ring

theorem outer_deriv (z : Z) (T : Operator) :
    ‖fderiv ℝ (out hₐ s σ) (y.resolved z) T‖ ≤ ((σ⁻¹)^2*(4/time s)^2) * ‖T‖ := by
  let c := y.resolved z
  have he : Pin.shift c T 0 = c := by simp [Pin.shift]
  have hl : HasDerivAt (fun t => raw a₀ s (Pin.shift c T t)) (-(F*T*F)) 0 :=
    ((((Pin.shift_deriv c T).sub_const ((a₀).shortGreen s)).const_mul F).mul_const F).neg
  have hh : HasFDerivAt (out hₐ s σ) (fderiv ℝ (out hₐ s σ) (y.resolved z)) (Pin.shift c T 0) := by
    rw [he];exact ((outer_smooth y hs z).differentiableAt le_rfl).hasFDerivAt
  have h₀ := outer_unit y hs z
  have hg := ((smooth h₀).differentiableAt le_rfl).hasFDerivAt
  have hr : HasFDerivAt (green (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G) 0)
      (fderiv ℝ (green (principal (matrixKinetic Gₐ hₐ) - (Complex.I*(σ:ℂ)) • free.G) 0) (raw a₀ s (y.resolved z)))
      (raw a₀ s (Pin.shift c T 0)) := by rw [he];exact hg
  have hq := hr.comp_hasDerivAt 0 hl
  change HasDerivAt (out hₐ s σ ∘ Pin.shift c T) _ _ at hq
  have hu := (hh.comp_hasDerivAt 0 (Pin.shift_deriv c T)).unique hq
  rw [hu,derivative h₀,norm_neg]
  have hv := tensorNorm (tensorNorm (factor_norm a₀ s) (le_refl ‖T‖)) (factor_norm a₀ s)
  have hn := (norm_neg (F*T*F)).le.trans hv
  refine (tensorNorm (tensorNorm (outer_norm y hs z) hn)
    (outer_norm y hs z)).trans_eq ?_
  ring

#print axioms outer_deriv
end Critical.Shield.Prescribed.Exposure
