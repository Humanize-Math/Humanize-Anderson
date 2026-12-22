import Critical.FastMetricJet
import Critical.MeterReading
import Critical.MeterAffine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndDriftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w v : Input} {t : ℝ}

open LinearFlow.Meter

/-- The measured local derivative contains a second, bounded insertion
when the screening symbol varies along with the physical kinetic matrix. -/
def drift (t : ℝ) (w v : Input) : UnitTorusOperator :=
  screenJet t (kinetic w.2.1) (kinetic v.2.1)

theorem Room.principal_small (h : s.Room w) : ‖kinetic w.2.1‖ ≤ 1/8 :=
  h.principal.trans (by linarith only [q.short])

theorem Room.entry_rate (h : s.Room w) (ht : 0 < t) (v : Input) (k : Grid 4) :
    fderiv ℝ (principalEntry t k) w v =
      metricSymbol (kinetic v.2.1) k + slopeAt t (kinetic w.2.1) (kinetic v.2.1) k := by
  let a := kinetic w.2.1
  let L := kinetic v.2.1
  have hd : HasDerivAt (fun x : ℝ => refSymbol (a+x • L) k) (metricSymbol L k) 0 := by
    simp_rw [LinearFlow.Meter.symbol_add]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (metricSymbol L k)).const_add
      (refSymbol a k))
  have hc := hd.add (corrSlope_deriv ht (refSymbol_pos (show ‖a+(0:ℝ) • L‖ ≤ 1/8 by
    simpa only [zero_smul,add_zero] using h.principal_small) k) hd)
  have he : HasDerivAt (fun x : ℝ => w+x • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w)
  have hm := (((h.entry_smooth ht k).differentiableAt le_rfl).hasFDerivAt :
    HasFDerivAt (principalEntry t k) _ w)
  have hm' : HasDerivAt (fun x : ℝ => principalEntry t k (w+x • v))
      (fderiv ℝ (principalEntry t k) w v) 0 := by
    have hz : w + (0:ℝ) • v = w := by simp
    have hu : HasFDerivAt (principalEntry t k) (fderiv ℝ (principalEntry t k) w)
        (w + (0:ℝ) • v) := by rwa [hz]
    exact hu.comp_hasDerivAt 0 he
  simp only [zero_smul,add_zero] at hc
  exact hm'.unique hc

private theorem metric_eq (v : State) (k : Grid 4) :
    metricSymbol (kinetic v) k = matrixSymbol (G v) k - matrixSymbol 1 k := by
  have ht := LinearFlow.Meter.symbol_add 0 (kinetic v) 1 k
  rw [zero_add,one_smul,one_mul,refSymbol,refSymbol,
    show G (0,0,0) = 1 by ext; simp [G]] at ht
  exact (eq_sub_of_add_eq' ht.symm)

theorem Room.drift_bound (h : s.Room w) (ht : 0 < t) (v : Input) :
    ‖drift t w v‖ ≤ 128*‖kinetic v.2.1‖/t := by
  let ψ := slopeAt t (kinetic w.2.1) (kinetic v.2.1)
  have hb (k : Grid 4) : ‖(ψ k:ℂ)‖ ≤ 128*‖kinetic v.2.1‖/t := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    have he : freeHeatSymbol (t/4) (massiveFrequency 1 k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (massiveFrequency_pos zero_lt_one k).le)
    refine (slopeAt_bound ht h.principal_small _ k).trans ?_
    unfold LinearFlow.Meter.cap
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (by positivity : 0 ≤ 16/t) he) (by positivity)).trans_eq (by ring)
  have hd := torusFourierMultiplier_norm_le (L := 1) _ (by positivity) hb
  refine le_trans (le_of_eq (congrArg norm ?_)) hd
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [drift,screenJet,harmonics_repr (slopeAt_sum ht h.principal_small _),torusFourierMultiplier_repr]

theorem Room.principal_form (h : s.Room w) (ht : 0 < t) (v : Input)
    (u : UnitTorusDomain) :
    principalRate t w v u =
      (⟪kineticJet v.2.1 u,(u:UnitTorusL2)⟫_ℂ).re +
        Local.quad (drift t w v) (u:UnitTorusL2) := by
  let e := (torusOperatorFourierBasis 1).repr
  let F := kineticJet v.2.1 u + drift t w v (u:UnitTorusL2)
  have he (k : Grid 4) :
      e F k = (fderiv ℝ (principalEntry t k) w v:ℂ) • e (u:UnitTorusL2) k := by
    unfold F e
    rw [map_add,lp.coeFn_add,Pi.add_apply,kineticJet_repr,drift,screenJet,
      harmonics_repr (slopeAt_sum ht h.principal_small _),h.entry_rate ht,
      metric_eq,Complex.ofReal_add,smul_eq_mul,add_mul]
  have hh : HasSum (fun k : Grid 4 => ⟪e F k,e (u:UnitTorusL2) k⟫_ℂ)
      ⟪e F,e (u:UnitTorusL2)⟫_ℂ := lp.hasSum_inner _ _
  rw [Local.quad,← Complex.add_re,← inner_add_left,← e.inner_map_map F (u:UnitTorusL2)]
  unfold principalRate
  apply HasSum.tsum_eq
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e F k,e (u:UnitTorusL2) k⟫_ℂ).re
  rw [he,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e (u:UnitTorusL2) k))

end Gauge
end Critical.Shield.Method.Vary
