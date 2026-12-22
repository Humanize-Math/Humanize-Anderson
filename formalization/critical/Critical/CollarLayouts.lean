import Critical.CollarRadius
import Critical.CollarLayout

/-! A uniform transition annulus. Its inner edge may enclose an
arbitrary fixed multiple of the noise-dependence radius. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContinuousMap ContDiff
namespace Profile
variable {r w : ℝ} (z : UnitTorus)

private theorem uniform :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ s, ‖deriv ramp s‖ ≤ B) ∧ (∀ s, ‖deriv partner s‖ ≤ B) ∧
      (∀ s, ‖deriv band s‖ ≤ B) ∧ (∀ s, ‖deriv cap s‖ ≤ B) := by
  obtain ⟨a,ha,ha'⟩ := ramp_good.bounded
  obtain ⟨b,hb,hb'⟩ := partner_good.bounded
  obtain ⟨c,hc,hc'⟩ := band_good.bounded
  obtain ⟨d,hd,hd'⟩ := cap_good.bounded
  exact ⟨1+a+b+c+d,by linarith,fun x => (ha' x).trans (by linarith),
    fun x => (hb' x).trans (by linarith),fun x => (hc' x).trans (by linarith),
    fun x => (hd' x).trans (by linarith)⟩

theorem layouts :
    ∃ B : ℝ, 0 < B ∧ ∀ {w r : ℝ}, 0 < w → B*w ≤ r → ∀ z : UnitTorus,
      (∀ x y, |radius z r x-radius z r y| ≤ (1/w)*dist x y) ∧
      ∃ k : ℝ, 0 ≤ k ∧ 4*k*w ≤ 1 ∧ Nonempty (Layout (radius z r) k) := by
  obtain ⟨A,hA,hj⟩ := exists_screeningDistanceWeight_jet_bound
  obtain ⟨D,hD,ha,hb,hc,hd⟩ := uniform
  have hd' := zero_lt_one.trans_le hD
  refine ⟨4*D*A+1,by positivity,?_⟩
  intro w r hw hr z
  have hr' := (show 0 < (4*D*A+1)*w by positivity).trans_le hr
  have he (i x) : ‖unitCutoffJet (complexify (screeningDistanceWeight z r 1)) i 1 x‖ ≤ A/r :=
    (hj z hr' zero_le_one i x).trans_eq (by rw [mul_one])
  have hk : 4*(D*(A/r))*w ≤ 1 := by
    rw [show 4*(D*(A/r))*w = (4*D*A*w)/r by ring]
    exact (div_le_one hr').mpr (by linarith only [hr,hw])
  refine ⟨?_,D*(A/r),by positivity,hk,⟨{
    χ := ramp_good.apply z hr' hd'.le ha he
    η := partner_good.apply z hr' hd'.le hb he
    θ := band_good.apply z hr' hd'.le hc he
    τ := cap_good.apply z hr' hd'.le hd he
    split := fun x => Real.sin_sq_add_cos_sq (angle (radius z r x))
    switch := ⟨fun _ h => (outside _ h).1,fun _ h => (far _ h).1⟩
    band := fun _ h h' => middle _ h h'
    inner := fun _ h => lower _ h
    outer := fun _ h => upper _ h
    full := fun _ h => full _ h
    endpt := fun _ h => endpt _ h }⟩⟩
  intro x y
  have hh : ContDiff ℝ ∞ (fun v =>
      complexify (screeningDistanceWeight z r 1) (torusProjection4 1 v)) :=
    Complex.ofRealCLM.contDiff.comp (screeningDistanceWeight_smooth z hr' 1)
  have hl := norm_unitTorusCutoff_sub_le_of_jet_bound _ hh (by positivity : 0 ≤ A/r) he x y
  change ‖(screeningDistanceWeight z r 1 x:ℂ)-(screeningDistanceWeight z r 1 y:ℂ)‖ ≤ _ at hl
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hl
  rw [radius,radius,sub_sub_sub_cancel_right]
  have hx : 4*(A/r) ≤ 1/w := (le_div_iff₀ hw).mpr
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity : 0 ≤ A/r) hD) (by norm_num : (0:ℝ) ≤ 4)) hw.le).trans hk)
  exact hl.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hx dist_nonneg))

end Profile
end Critical.Collar
