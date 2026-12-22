import Critical.TransitSeedAvailable
import PaperAlignment.ShapeSweepClip

/-! The initial gauge itself supplies the clipping estimate. No
pointwise choice of a clipping threshold along the segment is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSupplyParameters : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
namespace ShapeGauges


private theorem unclipped (p : Record.Point N 2) (z : Ω × ℝ)
    (hb : 0 < B) (hc : z ∉ changed φ W B p.i) :
    ‖p.noise φ W z‖ ≤ B/p.i.ε^2 := by
  rw [Record.Point.noise,torusScaledNoiseOperator,← map_smul,torusMultiplicationCLM_apply]
  refine (torusMultiplication_norm_le _).trans ((ContinuousMap.norm_le _
    (show 0 ≤ B / p.i.ε^2 by positivity)).mpr fun x => ?_)
  have hr : Resampling.field φ W p.i z x = ((Resampling.field φ W p.i z x).re : ℂ) :=
    Complex.ext rfl (by simp [Resampling.field,residual,φ.sample_real])
  have ht := (clampedPotential_eq_iff hb.le _).mp (Classical.byContradiction hc) x
  rw [ContinuousMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg p.g_positive.le,
    hr,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_mul,abs_of_pos (show 0 < coupling p.i.strength p.i.ε from p.g_positive)] at ht
  exact ht

theorem parameters (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {χ : UnitTorusMollifier} (s : Gauge W χ m B N) (x : State),
      Record.Parameters χ (Seed.copy W 0) (record s.pos x) (2*β)
        (Critical.Budget.tau Critical.Budget.a) := by
  let a := Critical.Budget.tau Critical.Budget.a
  have ha : a ≤ 180 := by norm_num [a,Critical.Budget.tau,Critical.Budget.a]
  filter_upwards [Record.coupling_rates (show 0 < 2*β by linarith only [q.beta]),
    Record.mass_limit 2,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(2*a+1)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (16*B))]
    with N hc hm hn hn' hB χ s x
  let p := record s.pos x
  obtain ⟨-,hg,hg'⟩ := hc p.i p.size
  refine ⟨hn,by change 2*a+1 ≤ _; linarith only [hn'],hm _ p.mass,hg,hg',?_⟩
  have he : Real.exp N = 1/p.i.ε := by
    exact (congrArg Real.exp p.size.length.symm).trans
      (Real.exp_log (one_div_pos.mpr p.i.positive))
  have hb : B / p.i.ε ^ 2 ≤ Real.exp (6*N)/16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    calc
      _ = 16*B * Real.exp N ^ 2 := by rw [he, div_pow, one_pow]; ring
      _ ≤ Real.exp N * Real.exp N ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
      _ ≤ Real.exp (6*N) := by rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith
  refine (measureReal_mono ?_).trans ((s.start x).price.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ha) s.pos.le)))
  intro z hz
  exact Classical.byContradiction fun h => (not_le_of_gt hz)
    ((unclipped p z (s.start x).hb h).trans hb)

end ShapeGauges
end Critical.Shield.Method.Vary
end
