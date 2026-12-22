import Critical.JointHighDelayedStep
import Critical.AlarmIncrementPaid

/-! A logarithmic collection of independent-cell estimates at the
earlier physical lengths suffices for all the delayed test pairs. -/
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


namespace Forecast
open Increment

variable {C price H : ℝ} {Y : ℕ → Space Ω → ℝ} {p : ℕ} {η : ℕ → ℝ}

private theorem excess {c : ℝ} (hc : c < 3) (hk : 0 < C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-(3*L))+C*(1+Real.log L)*(4*Real.exp (-(4*L))) ≤ Real.exp (-c*L) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_poly_mul_exp_neg_le_exp (C := 1+4*C) (p := 1) hc] with L hl hh
  rw [Real.rpow_one] at hh
  have hL := zero_lt_one.trans_le hl
  have hM : Real.exp (-(4*L)) ≤ Real.exp (-(3*L)) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have hd : 1+Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hL]
  have he := mul_le_mul_of_nonneg_left hd hk.le
  have hx := Real.log_nonneg hl
  rw [neg_mul]
  refine le_trans ?_ hh
  have h₀ := mul_le_mul he (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)
  have h₁ := le_mul_of_one_le_left (Real.exp_pos (-(3*L))).le hl
  linarith only [h₀,h₁]



def Applied (P : ProbabilityMeasure Ω) (v : ℕ → Look Ω m)
    (Y : ℕ → Space Ω → ℝ) (η : ℕ → ℝ) (C H : ℝ) (p : ℕ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    ∃ bad : Set (Space Ω), (supply P).real bad ≤ Real.exp (-(3*(v n).N)) ∧
      Nonempty (Row (supply P) (Y n) (v n).N (η n) C H (e n) p bad)

theorem Applied.paid (b : Applied P v Y η C H p) (hk : 0 < C) (hH : 0 ≤ H)
    (hl : Tendsto (fun n => (v n).N) atTop atTop) (hr : price < 3) :
    Look.Paid P v price Y (fun n => H*(Increment.cost C*η n^2*count (η n))) := by
  obtain ⟨e,he,hb⟩ := b
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  have h₀ := (((drift_zero C p).comp hl).const_mul H).add he
  rw [mul_zero,add_zero] at h₀
  refine ⟨_,h₀,c,hc,?_⟩
  filter_upwards [hb,hl.eventually_ge_atTop 1,hl.eventually (palette C),
    hl.eventually (excess hc' hk)] with n hn hL hK hp
  obtain ⟨bad,hs,⟨a⟩⟩ := hn
  rw [← ofReal_measureReal (μ := supply P) (measure_ne_top (supply P) _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (((a.tail hk hH hL hK).trans (add_le_add hs le_rfl)).trans hp)
  refine measureReal_mono ?_
  intro z hz
  change _ + (H*Increment.drift C (v n).N p + e n) < ‖Y n z‖ at hz
  rw [Real.norm_eq_abs] at hz
  exact lt_of_eq_of_lt (by ring) hz

end Forecast

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

def Ordinary : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 < C ∧ ∀ᶠ j in atTop, ∀ R Q i k,
    Forecast.Applied P v (a.delta d (j,R,Q,i,k))
      (fun n => (v n).relative j) C (units d R Q i k) p

theorem changes {price : ℝ} (hb : a.Ordinary d) (hr : price < 3) :
    a.Changes d price := by
  obtain ⟨C,p,hC,hh⟩ := hb
  refine ⟨Increment.cost C,4,Increment.cost_nn hC,hh.mono fun j hj R Q i k => ?_⟩
  have hu : 0 ≤ units d R Q i k :=
    mul_nonneg (rareWeightedProbeNorm_nonneg _ (d.compact R i))
      (rareWeightedProbeNorm_nonneg _ (d.compact Q k))
  have he := (hj R Q i k).paid hC hu a.large hr
  simpa only [mul_comm (units d R Q i k),bill,Increment.count] using he

end Journey
end PointCut.Look
end Critical.Shield.Method
