import Critical.JointHighInitialLaw

/-! The initial microscopic radius becomes negligible relative to
the reading radius as the depth increases. Its logarithmic loss is
controlled on precisely the branch with a raw reading. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

namespace Journey
variable (a : Journey v W φ L B J rates e K)

def initialRatio (n : ℕ) := Real.exp (Boot.start (a.visit n))/Real.exp (v n).x

theorem initial_pos (n : ℕ) : 0 < a.initialRatio n :=
  div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem initial_before (n j : ℕ) : Boot.start (a.visit n) ≤ (v n).date j := by
  rw [Boot.start,a.rlog _ _ (Nat.zero_le _)]
  exact (v n).a.r.logPoint_mono (Nat.zero_le _)

theorem initial_le (n : ℕ) : Real.exp (Boot.start (a.visit n)) ≤ Real.exp (v n).x :=
  (Real.exp_le_exp.mpr (a.initial_before n 0)).trans (a.radius n 0)

theorem initial_limit : Tendsto a.initialRatio atTop (𝓝[>] 0) := by
  rw [nhdsWithin,tendsto_inf,tendsto_principal]
  refine ⟨?_,Eventually.of_forall fun n => a.initial_pos n⟩
  have he := a.depth_zero.sqrt
  rw [Real.sqrt_zero] at he
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n => hr.trans (a.initial_pos n),?_⟩
  intro r hr
  obtain ⟨j,hj⟩ := (he.eventually (gt_mem_nhds hr)).exists
  filter_upwards [((a.ratio j).sqrt.eventually (gt_mem_nhds hj))] with n hn
  have hh : a.initialRatio n ≤ (v n).relative j := by
    rw [← a.ratio_eq]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (a.initial_before n j)) (Real.exp_pos _).le
  exact hh.trans_lt hn

theorem initial_depth (n : ℕ) (h : ¬ (v n).Late) :
    1+|Real.log (a.initialRatio n)| ≤ 20*(1+Real.log (v n).N) := by
  have hh : Boot.start (a.visit n) ≤ (v n).x := Real.exp_le_exp.mp (a.initial_le n)
  have he : (v n).fine < Boot.start (a.visit n) := by
    rw [Boot.start,a.rlog _ _ (Nat.zero_le _)]
    exact lt_of_not_ge h
  change Real.log ((v n).N^(-20:ℝ)*Real.exp (v n).x) < _ at he
  have h₁ : 0 < (v n).N := (v n).a.i.length_pos
  rw [Real.log_mul (Real.rpow_pos_of_pos h₁ _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h₁,Real.log_exp] at he
  rw [initialRatio,Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_exp,abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [he]

end Journey
end PointCut.Look
end Critical.Shield.Method
