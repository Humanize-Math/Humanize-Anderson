import Critical.TransitHeatSupport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {τ R M E J : ℝ} {x : UnitTorus} {f : UnitTorusL2}

def Tight (hτ : 0 < τ) (x : UnitTorus) (R M E : ℝ) (f : UnitTorusL2) : Prop :=
  ∃ u : UnitTorusL2, Confined x R u ∧ ‖u‖ ≤ M ∧ ‖f-torusFourierHeat τ hτ.le u‖ ≤ E

def total (τ R : ℝ) (n : ℕ) (M E J : ℝ) :=
  E + ((7/8:ℝ)^n*M + 9^n*(E+(J+heatLoss R τ*(J+(E+M)))))

/-- The factor 9^n multiplies only the original heat residual and
the two spatial tails. The recovered leg itself has norm at most M. -/
theorem tight (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) (hR : 0 < R)
    (hf : Prefilter (show 0 < 2*τ by positivity) M E f)
    (hj : CloseTo x R J f) : Tight hτ x (6*R) M (total τ R n M E J) f := by
  let X := 1-LocalAverage.restrict x (3*R)
  have h₃ : 0 < 3*R := by positivity
  have hx : ‖X‖ ≤ 1 := (LocalAverage.interior x h₃).1
  obtain ⟨g,hg,hg'⟩ := hj
  have hm : ‖f‖ ≤ E+M := by
    obtain ⟨u,hu,hu'⟩ := hf
    have hh := (ContinuousLinearMap.le_opNorm _ u).trans ((mul_le_of_le_one_left
      (norm_nonneg _) (torusFourierHeat_norm_le (2*τ) (by positivity) (L := 1))).trans hu)
    have h := (norm_add_le _ _).trans (add_le_add hu' hh)
    rwa [sub_add_cancel] at h
  have hk : ‖g‖ ≤ J+(E+M) := by
    have h := (norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).le.trans hg') hm)
    rwa [sub_add_cancel] at h
  have hp := (norm_nonneg _).trans hk
  have hJ := (norm_nonneg _).trans hg'
  have ht : 0 ≤ heatLoss R τ := by unfold heatLoss; positivity
  have hs : ∀ l ≤ n, ‖X (wave hτ n l f)‖ ≤ J+heatLoss R τ*(J+(E+M)) := by
    intro l hl
    have ha := (wave_tail hτ hn hR hg l hl).trans (mul_le_mul_of_nonneg_left hk ht)
    have he := ((wave hτ n l).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans hg')
    have hb := (X.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans he)
    have hh := (norm_add_le _ _).trans (add_le_add hb ha)
    rwa [map_sub,map_sub,sub_add_cancel] at hh
  obtain ⟨v,hv,hv',hv''⟩ := local_preimage hτ hn hx (by positivity) hf hs
  let u := LocalAverage.restrict x (3*R) v
  obtain ⟨hc,hsup⟩ := LocalAverage.support x h₃
  have hu : Confined x (6*R) u := by
    filter_upwards [hsup v] with y hy
    intro hd
    exact hy.2 (by linarith only [hd])
  refine ⟨u,hu,(ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans hv),?_⟩
  have hv₁ : ‖v-u‖ ≤ _ := hv''
  have hg₁ := ((torusFourierHeat τ hτ.le).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans hv₁)
  have hh := (norm_add_le _ _).trans (add_le_add hv' hg₁)
  rw [map_sub,sub_add_sub_cancel] at hh
  exact hh

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
