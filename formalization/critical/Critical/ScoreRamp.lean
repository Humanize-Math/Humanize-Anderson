import Critical.StripFresh

/-! A one-sided change of cutoff preserving both the strength and
the normalized clock, including equality cases at the boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {x : State}

def ramp (M : ℝ) (x : State) (t : ℝ) : State :=
  (x.1,x.2.1 * Real.sqrt M / Real.sqrt t,x.2.2)

theorem ramp_cont (x : State) (M : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (ramp M x) t :=
  continuousAt_const.prodMk
    ((continuousAt_const.div (Real.continuous_sqrt.continuousAt) (Real.sqrt_pos.mpr ht).ne').prodMk
      continuousAt_const)

theorem ramp_eq (x : State) (hm : 0 < M) : ramp M x M = x := by
  simp only [ramp,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hm).ne']

theorem ramp_safe (hm : 0 < M) (hj : 0 < J) (hn : 64*J < M)
    (hx : Trajectory.Body.Safe β J M x) :
    ∀ᶠ t in 𝓝[≤] M, Trajectory.Body.Safe β J t (ramp M x t) := by
  have he := mass_open hj hn hm hx
  have hc : ContinuousAt (fun t => 2*Real.exp (2*t)) M := by fun_prop
  have hr : ContinuousAt (fun t => J*(ramp M x t).2.1^2/(Real.exp (-t))^2) M :=
    (continuousAt_const.mul ((ramp_cont x M hm).snd.fst.pow 2)).div
      (by fun_prop) (sq_pos_of_pos (Real.exp_pos _)).ne'
  have hp : |x.1-1| < J*(ramp M x M).2.1^2/(Real.exp (-M))^2 := by
    rw [ramp_eq x hm]
    exact hx.bound
  have hb : ∀ᶠ t in 𝓝 M, |x.1-1| < J*(ramp M x t).2.1^2/(Real.exp (-t))^2 :=
    hr.eventually (lt_mem_nhds hp)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hm),
    nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds he)),nhdsWithin_le_nhds hb] with t hu ht ha h
  refine ⟨⟨?_,ha.le,hx.matrix⟩,h,?_,hx.small.trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hu))⟩
  · change x.2.1 * Real.sqrt M / Real.sqrt t * Real.sqrt t ∈ _
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']
    exact hx.strength
  change |2*Real.pi^2 / (x.2.1 * Real.sqrt M / Real.sqrt t)^2 *
      Real.sqrt (Trajectory.Body.G x).det / t - 1| ≤ _
  rw [div_pow,mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt ht.le]
  have hg : x.2.1 ≠ 0 := by
    intro he
    have hg := hx.strength.1
    rw [he,zero_mul] at hg
    exact (not_le.mpr Real.pi_pos) hg
  rw [show 2*Real.pi^2 / (x.2.1^2 * M / t) * Real.sqrt (Trajectory.Body.G x).det / t =
      2*Real.pi^2/x.2.1^2 * Real.sqrt (Trajectory.Body.G x).det / M by field_simp; ring]
  exact hx.clock

end Gauge
end Critical.Shield.Method.Vary
