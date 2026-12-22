import Critical.SpatialRestartFourthKernelSq

/-! Physical exponential inputs. The estimate is simultaneous in the
center, all positive radii and every representative satisfying the envelope. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 570000
local notation "ν" => (volume : Measure UnitTorus)

def PhysicalInput (c D r : ℝ) (x : UnitTorus) (f : UnitTorusL2) : Prop :=
  ∀ᵐ y ∂ν, ‖f y‖ ≤ D / r^2 * Real.exp (-c * dist y x / r)

theorem input_square (u : UnitTorusL2) :
    ‖u‖^2 = ∫ y, ‖u y‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  exact real_inner_self_eq_norm_sq _

theorem input_envelope {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r : ℝ}, 0 < r → ∀ {x : UnitTorus} {f : UnitTorusL2},
      PhysicalInput c D r x f → ‖f‖ ≤ B ∧
      ∀ m : ℝ, 0 ≤ m → (∫ y in (Metric.ball x (m*r))ᶜ, ‖f y‖^2 ∂ν) ≤ B^2 * Real.exp (-c*m) := by
  obtain ⟨K,hK,hw⟩ := Quartic.window_mass (by positivity : 0 < 6*c)
  let B := Real.sqrt (D^2*K) + 1
  have hb : 0 < B := by unfold B; positivity
  have hD : D^2*K ≤ B^2 :=
    (Real.sq_sqrt (by positivity : 0 ≤ D^2*K)).ge.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
  refine ⟨B,hb,?_⟩
  intro r hr x f hf
  let w := window (6*c/(6*r)) x
  have hct : Continuous w := by unfold w window; fun_prop
  have hif : Integrable (fun y => ‖f y‖^2) ν := (Lp.memLp f).integrable_norm_pow (p:=2) (by decide)
  have est (m : ℝ) :
      (∫ y in (Metric.ball x (m*r))ᶜ, ‖f y‖^2 ∂ν) ≤ B^2 * Real.exp (-c*m) := by
    let d := (D/r^2)^2 * Real.exp (-c*m)
    have hd : 0 ≤ d := by unfold d; positivity
    have hw' : Integrable (fun y => d*w y) ν :=
      (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    refine (integral_mono_ae hif.integrableOn hw'.integrableOn ?_).trans
      ((setIntegral_le_integral hw' (.of_forall fun _ => mul_nonneg hd (window_nn _ _ _))).trans ?_)
    · filter_upwards [ae_restrict_of_ae hf,ae_restrict_mem measurableSet_ball.compl] with y hy hz
      have hy' : m*r ≤ dist y x := not_lt.mp (show ¬ dist y x < m*r from hz)
      refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans ?_
      rw [mul_pow,show d*w y = (D/r^2)^2 * (Real.exp (-c*m) * w y) by rw [← mul_assoc]]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [sq,← Real.exp_add,show w y = Real.exp (-(6*c/(6*r))*dist x y) from rfl,
        ← Real.exp_add,Real.exp_le_exp,dist_comm x y]
      apply add_le_add
      · rw [div_le_iff₀ hr]
        linarith only [mul_le_mul_of_nonneg_left hy' hc.le]
      · exact le_of_eq (by ring)
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hw hr x) hd).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
      unfold d
      field_simp
      ring
  refine ⟨?_,fun m _ => est m⟩
  apply (sq_le_sq₀ (norm_nonneg _) hb.le).mp
  rw [input_square]
  simpa using est 0

end Critical.Shield.Spatial

