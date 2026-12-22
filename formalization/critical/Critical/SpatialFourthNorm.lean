import Critical.SpatialFourthVolume

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthNormProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


def energy (Q : C(UnitTorus,ℝ)) := Real.sqrt (∫ y, (Q y)^2 ∂ν)

theorem energy_nn (Q : C(UnitTorus,ℝ)) : 0 ≤ energy Q := Real.sqrt_nonneg _

theorem energy_sq (Q : C(UnitTorus,ℝ)) : energy Q ^ 2 = ∫ y, (Q y)^2 ∂ν :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem mass_close (x y : UnitTorus) (Q : C(UnitTorus,ℝ)) (hy : dist y x ≤ s) :
    mass y R w Q ≤ mass x (R+s) w Q := by
  have hi : Integrable (fun y => (Q y)^2) ν :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Real.sqrt_le_sqrt
  refine setIntegral_mono_set hi.integrableOn (.of_forall fun _ => sq_nonneg _) ?_
  refine .of_forall fun z hz => ?_
  change dist z y ≤ R+2*w at hz
  change dist z x ≤ R+s+2*w
  linarith only [dist_triangle z y x,hy,hz]

theorem mass_integrable (Q : C(UnitTorus,ℝ)) (R w : ℝ) :
    Integrable (fun x => (mass x R w Q)^2) ν := by
  let f (z : UnitTorus × UnitTorus) := (Q z.2)^2
  let E := {z : UnitTorus × UnitTorus | dist z.2 z.1 ≤ R+2*w}
  have hE : MeasurableSet E := measurableSet_le
    (continuous_snd.dist continuous_fst).measurable measurable_const
  have hc : Continuous f := (Q.continuous.comp continuous_snd).pow 2
  have hf : Integrable f ((ν).prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F (x y : UnitTorus) := E.indicator f (x,y)
  have he : Integrable (Function.uncurry F) ((ν).prod ν) := hf.indicator hE
  have eq (x : UnitTorus) : mass x R w Q ^ 2 = ∫ y, F x y ∂ν := by
    rw [mass,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
      ← integral_indicator (show MeasurableSet (region x R w) from measurableSet_closedBall)]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have hxy : (x,y) ∈ E ↔ y ∈ region x R w := Iff.rfl
    unfold F
    by_cases hit : (x,y) ∈ E
    · simp [hit,hxy.mp hit,f]
    · simp [hit,mt hxy.mpr hit]
  simp_rw [eq]
  exact he.integral_prod_left

theorem energy_le (Q U : C(UnitTorus,ℝ)) (h : 0 < R+2*w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ x, |U x| ≤ A*mass x R w Q+B) :
    energy U ≤ 2*(A*(4*(R+2*w))^2*energy Q+B) := by
  have h₀ := energy_nn Q
  have hi := mass_integrable Q R w
  have hh : Integrable (fun y => (U y)^2) ν :=
    (U.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : UnitTorus) : U x^2 ≤ 2*A^2*(mass x R w Q)^2 + 2*B^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (hu x) 2
    rw [sq_abs] at H
    linarith only [H,sq_nonneg (A*mass x R w Q-B)]
  have hs := integral_mono hh ((hi.const_mul (2*A^2)).add (integrable_const (2*B^2))) he
  simp only [Pi.add_apply,integral_add (hi.const_mul (2*A^2)) (integrable_const (2*B^2)),
    integral_const_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,one_mul] at hs
  have H := mass_integral Q h
  rw [← energy_sq] at H
  apply (sq_le_sq₀ (energy_nn _) (by positivity : 0 ≤ 2*(A*(4*(R+2*w))^2*energy Q+B))).mp
  rw [energy_sq U]
  refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left H (by positivity)) le_rfl).trans ?_)
  nlinarith only [sq_nonneg (A*(4*(R+2*w))^2*energy Q),sq_nonneg B,
    mul_nonneg (by positivity : 0 ≤ A*(4*(R+2*w))^2*energy Q) hB]

end Gate
end Critical.Shield.Spatial
