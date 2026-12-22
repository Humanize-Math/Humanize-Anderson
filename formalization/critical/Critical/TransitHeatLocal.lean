import Critical.TransitHeatHalf

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
namespace Backheat
open Finset


variable {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 0 < n)
variable {f : UnitTorusL2} {X : UnitTorusOperator} {M E L : ℝ}

include hn

/-- If all forward heats of f up to time τ are small after applying X,
then there is a preimage at τ with a quantitative X-tail. -/
theorem local_preimage (hX : ‖X‖ ≤ 1) (hL : 0 ≤ L)
    (hf : Prefilter (show 0 < 2*τ by positivity) M E f)
    (he : ∀ l ≤ n, ‖X (wave hτ n l f)‖ ≤ L) :
    ∃ v, ‖v‖ ≤ M ∧ ‖f - torusFourierHeat τ hτ.le v‖ ≤ E ∧
      ‖X v‖ ≤ (7/8:ℝ)^n * M + 9^n * (E+L) := by
  obtain ⟨u,hu,hu'⟩ := hf
  let v := wave hτ n n u
  let g := wave hτ n (2*n) u
  have hh : ‖f-g‖ ≤ E := by unfold g; rw [wave_double hτ n hn]; exact hu'
  have hg : torusFourierHeat τ hτ.le v = g := by
    unfold v g
    rw [wave_heat hτ n hn,wave_double hτ n hn,torusFourierHeat_unit_add_apply]
    congr 2
    exact (two_mul _).symm
  have hm : ‖v‖ ≤ M :=
    ((wave hτ n n).le_opNorm _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans hu)
  have he' : 0 ≤ E := (norm_nonneg _).trans hh
  refine ⟨v,hm,by rwa [hg],?_⟩
  let w := recover n (fun l => wave hτ n l g)
  have h₁ : ‖X (v-w)‖ ≤ (7/8:ℝ)^n * M :=
    (X.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans
      ((loss hτ n u).trans (mul_le_mul_of_nonneg_left hu (by positivity))))
  have h₂ : ‖X w‖ ≤ 9^n * (E+L) := by
    unfold w
    rw [recover_map]
    refine recover_bound _ _ (by positivity) ?_
    intro k hk
    have hu'' : ‖wave hτ n k (g-f)‖ ≤ E :=
      ((wave hτ n k).le_opNorm _).trans ((mul_le_of_le_one_left
        (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans
        ((norm_sub_rev _ _).le.trans hh))
    have hx : ‖X (wave hτ n k (g-f))‖ ≤ E :=
      (X.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans hu'')
    have hv := (norm_add_le _ _).trans (add_le_add hx (he k hk))
    rwa [map_sub,map_sub,sub_add_cancel] at hv
  have hv := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rwa [map_sub,sub_add_cancel] at hv

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
