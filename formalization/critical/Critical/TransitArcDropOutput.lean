import Critical.TransitArcDropMedium
import Critical.AlarmMassImpact

noncomputable section
namespace Critical.LinearFlow.Meter.Drop
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
open Shield.Alarm Shield.Alarm.Mass Seed Modes
set_option maxHeartbeats 210000

local notation "E₀" => UnitTorusL2
local instance arcDropOutputOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a : Coordinates.Kinetic} {s t w δ κ K R : ℝ} {D : Modes.Kinetic}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {ha : ‖a‖ ≤ 1/8}

def output (g : Cover w) (i : Fin g.n) (a : Coordinates.Kinetic) (x : E₀) :=
  refSum (w^2) a 0*(⟪slice g i unitVector,x⟫_ℂ).re/w^2

theorem output_sum (hw : 0 < w) (g : Cover w)
    (hD : d.ref.D = (matrixKinetic G hG).D)
    {p : Medium (crossHeat ha) (matrixKinetic G hG) (w^2) δ} (hp : p.U = d.V z) :
    ordinary d (w^2) a 0 z + refSum (w^2) a 0 =
      w^2 * ∑ i, output g i a (p.state unitVector) := by
  simp only [output,← Finset.sum_div,mul_div_cancel₀ _ (sq_pos_of_pos hw).ne',
    ← Finset.mul_sum,← Complex.re_sum,← sum_inner,slice_sum]
  rw [cross_unit hw hD hp,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  unfold ordinary Meter.diagonal entry unitVector
  ring

theorem output_meas (g : Cover w) (i : Fin g.n) (a : Coordinates.Kinetic) :
    Measurable (output g i a) := by
  have hh : Continuous (fun x : E₀ => (⟪slice g i unitVector,x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact (measurable_const.mul hh.measurable).div_const _

private theorem factor (hw : 0 < w) (hu : w ≤ 1) (g : Cover w) (i : Fin g.n)
    (ha : ‖a‖ ≤ 1/8) : refSum (w^2) a 0*‖slice g i unitVector‖ ≤ 32 := by
  have ht := sq_pos_of_pos hw
  have he : refSymbol a 0 = 1 := by
    simp [refSymbol,matrixSymbol,matrixForm,periodicFrequency]
  have hc : w^2*refSum (w^2) a 0 ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time ht zero_lt_one)
      (sq_nonneg w)
    rw [mul_inv_cancel₀ ht.ne'] at hh
    rw [refSum,refShift,he]
    linarith only [hh,pow_le_one₀ hw.le hu (n:=2)]
  exact (mul_le_mul_of_nonneg_left (slice_unit g i hw) (refSum_pos ht ha _).le).trans
    (by linarith only [hc])

theorem output_bound (hw : 0 < w) (hu : w ≤ 1) (g : Cover w) (i : Fin g.n)
    (ha : ‖a‖ ≤ 1/8) (v : E₀) {A : ℝ}
    (hv : ballNorm (g.center i) w v ≤ w^2*A) :
    |output g i a v| ≤ 32*A := by
  have hp := refSum_pos (sq_pos_of_pos hw) ha 0
  rw [output,abs_div,abs_of_pos (sq_pos_of_pos hw),div_le_iff₀ (sq_pos_of_pos hw),
    abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (inside_inner (slice_inside g i unitVector))) hp.le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul (factor hw hu g i ha) hv (norm_nonneg _) (by norm_num)).trans_eq (by ring)

def outputSize (δ κ : ℝ) := 32*(greenCost δ κ 1*32)
def outputError (δ κ K : ℝ) := 32*Shield.Alarm.Mass.remote δ κ 1*((K+K)*(1+K/δ))

variable {p q : Medium (crossHeat ha) (matrixKinetic G hG) (w^2) δ}

theorem output_fixed (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (g : Cover w) (i : Fin g.n) (ht : p.Transfer w κ) :
    |output g i a (p.state unitVector)| ≤ outputSize δ κ := by
  refine output_bound hw hu g i ha _ ?_
  have h := cross_state_local hw hu hd hk ht g (g.center i) 1
  rwa [one_mul,mul_assoc (w^2)] at h

theorem output_difference (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (g : Cover w) (i : Fin g.n) (ht : p.Transfer w κ)
    (hp : ‖p.U‖ ≤ K) (hq : ‖q.U‖ ≤ K)
    (hl : ∀ f, Inside f (g.center i) (R/2) → p.U f = q.U f) :
    |output g i a (p.state unitVector) - output g i a (q.state unitVector)| ≤
      outputError δ κ K * Real.exp (-(κ/6)*(R/w)) := by
  have he (u v : E₀) : output g i a u - output g i a v = output g i a (u-v) := by
    rw [output,output,output,inner_sub_right,Complex.sub_re,mul_sub,sub_div]
  rw [he]
  unfold outputError
  rw [mul_assoc (32*_),mul_assoc 32]
  refine output_bound hw hu g i ha _ ?_
  have hh := state_difference hw hu hd hk ht g hp hq hl 1
  rw [one_mul,show -(κ/3)*(R/2/w) = -(κ/6)*(R/w) by ring] at hh
  exact hh.trans_eq (by ring)

end Critical.LinearFlow.Meter.Drop
