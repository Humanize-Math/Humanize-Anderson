import Critical.AlarmPulseChart
import Critical.AlarmRawWindow
import FixedMass.RareRayleighDilationBall

/-! Identification of a compact pulse in the moving chart. Only the
central lattice translate intersects its support at small radii. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

private theorem outer_lattice {w : ℝ} (hw : 0 < w) {x : Coordinates 4}
    (hx : x ∈ centeredFundamentalCell4 w⁻¹) {k : Grid 4} (hk : k ≠ 0) :
    1/2 ≤ ‖w • x + gridPoint 1 k‖ := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hk' : 1 ≤ |(k i : ℝ)| := by
    have h : (1:ℤ) ≤ |k i| := by
      rcases lt_or_gt_of_ne hi with hn|hp
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp]; omega
    exact_mod_cast h
  have hw' : |w*x i| ≤ 1/2 := by
    have hj : x i ∈ Ico (-w⁻¹ / 2) (w⁻¹ / 2) := mem_univ_pi.mp hx i
    have hj' : |x i| ≤ w⁻¹/2 := abs_le.mpr ⟨by linarith only [hj.1],hj.2.le⟩
    rw [abs_mul,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left hj' hw.le).trans_eq (by field_simp)
  have hc : ‖(w • x + gridPoint 1 k) i‖ ≤ ‖w • x + gridPoint 1 k‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mp le_rfl i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,gridPoint,one_mul,Real.norm_eq_abs] at hc
  have hh := abs_sub (w*x i+(k i:ℝ)) (w*x i)
  rw [add_sub_cancel_left] at hh
  linarith only [hk',hw',hh,hc]

variable (b : Window) (v : Pulse) (k : RareWeakPDETest)

theorem lift (hp : v.p = k.value) (hd : Real.sqrt b.t * v.δ < 1/2)
    (hk : tsupport k.value ⊆ rareCenteredOpenCell b.L) :
    PulseLimit.input v (Real.sqrt_pos.mpr b.pos) b.z = b.view.adjoint k.asLp := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  have hw := Real.sqrt_pos.mpr b.pos
  have hm : MeasurePreserving (fun z : UnitTorus => z-b.z) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-b.z))
  apply Lp.ext
  filter_upwards [torusTranslationIsometry_coe b.z (v.periodized hw),
    hm.quasiMeasurePreserving.ae (v.periodized_coe hw),b.test_lift k hk] with y hy hy' he
  have hx : b.point y ∈ centeredFundamentalCell4 (Real.sqrt b.t)⁻¹ :=
    rareCenteredRepresentative_mem b.L _
  have hz : y-b.z = torusProjection4 1 (Real.sqrt b.t • b.point y) := by
    have hs : Real.sqrt b.t = b.L⁻¹ := (inv_inv _).symm
    rw [hs,Window.point,←rareCenteredRepresentative_dilation,
      torusProjection4_rareCenteredRepresentative,rareTorusDilation_expansion]
  rw [he,b.testC_eq k hk,PulseLimit.input,hy,hy']
  change (torusRealMollifier 1 (v.scaled (Real.sqrt b.t)) (y-b.z):ℂ) = _
  rw [hz,torusRealMollifier_cast,torusPeriodizedMollifier_projection,
    mollifierPeriodize,tsum_eq_single (0 : Grid 4)]
  · have h₀ : gridPoint 1 (0:Grid 4) = 0 := by ext; simp [gridPoint]
    rw [h₀,add_zero,Pulse.scaled,inv_smul_smul₀ hw.ne',Real.sq_sqrt b.pos.le,hp]
  · intro j hj
    rw [v.scaled_support hw _ (hd.trans_le (outer_lattice hw hx hj)),Complex.ofReal_zero]

end Critical.Shield.Alarm.Selection

