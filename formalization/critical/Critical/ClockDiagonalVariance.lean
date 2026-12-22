import Critical.ClockDiagonalAverage

/-! The covariance term in the variance increment, with a quadratic remainder. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable {X : ℝ} (p : g.Shot (-N/100)) (h : g.Room w) (b : g.Large X N)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)



private theorem variance_split {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {x y z : Z → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (hz : MemLp z 2 μ) {t : ℝ} (ht : t ≠ 0) :
    variance y μ - variance z μ =
      2*t*(∫ s, (x s - ∫ r, x r ∂μ) * ((y s-z s)/t) ∂μ) +
        (variance (y-x) μ - variance (z-x) μ) := by
  let a := ∫ r, x r ∂μ
  have hi := hx.integrable (by norm_num)
  have hj := hy.integrable (by norm_num)
  have hk := hz.integrable (by norm_num)
  have h₀ : (fun s => 2*t*((x s-a)*((y s-z s)/t))) =
      fun s => (y s^2-z s^2)-((y s-x s)^2-(z s-x s)^2)-2*a*(y s-z s) := by
    funext s
    field_simp
    ring
  have h₁ := hy.integrable_sq.sub hz.integrable_sq
  have h₂ := (hy.sub hx).integrable_sq.sub (hz.sub hx).integrable_sq
  change _ = 2*t*(∫ s, (x s-a)*((y s-z s)/t) ∂μ) + _
  erw [← integral_const_mul,h₀,integral_sub (h₁.sub h₂) ((hj.sub hk).const_mul _),
    integral_sub h₁ h₂,integral_sub hy.integrable_sq hz.integrable_sq,
    integral_sub (hy.sub hx).integrable_sq (hz.sub hx).integrable_sq,
    integral_const_mul,integral_sub hj hk,variance_def' hy,variance_def' hz,
    variance_def' (hy.sub hx),variance_def' (hz.sub hx)]
  simp only [Pi.pow_apply,Pi.sub_apply,integral_sub hj hi,integral_sub hk hi,a]
  ring

theorem mode_lp (k : Grid 4) (x : Input) : MemLp (p.observedMode k x) 2 ν₀ := by
  obtain ⟨C,_,hc⟩ := p.uniform_mode
  exact MemLp.of_bound (p.mode_meas k x).aestronglyMeasurable C (.of_forall fun z => hc k x z)

variable {v : Input} {ε : ℝ}
theorem fixed_second (v : Input) (k : Grid 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 (0:ℝ),
      (∫ z, (p.fixedMode h v k u z - p.observedMode k w z)^2 ∂ν₀) ≤ C*u^2 := by
  obtain ⟨C,_,hc⟩ := p.fixed_bounded h v k
  refine ⟨C^2,sq_nonneg _,?_⟩
  filter_upwards [hc,(p.fixed_bounded h v k).moment ν₀] with u hu hm
  refine (integral_mono ((hm.sub (p.mode_lp k w)).integrable_sq)
    (integrable_const (C^2*u^2)) (fun z => ?_)).trans_eq (by simp)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hu.2 z).2 2
  rw [p.fixed_zero,mul_pow,sq_abs,sq_abs] at hh
  exact hh

theorem variance_motion (hw : ∀ᶠ u in 𝓝 w, g.Room u) (he : 0 < ε)
    (hc : ∀ᶠ u in 𝓝[>] (0:ℝ),
        |∫ z, p.diagCenteredMode w z*p.modeSecant h v 0 u z ∂ν₀| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), |variance (p.observedMode 0 (w+u • v)) ν₀ -
      variance (p.fixedMode h v 0 u) ν₀| ≤ 3*ε*u := by
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  obtain ⟨C,hC,h₁⟩ := p.mode_second
  obtain ⟨D,hD,h₂⟩ := p.fixed_second h v 0
  have hn : ∀ᶠ u in 𝓝 (0:ℝ), (C*‖v‖^2+D)*u < ε :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds
      (show (C*‖v‖^2+D)*id 0 < ε by simpa using he))
  have hg := (ht.eventually hw).and (hn.and (h₂.and ((p.fixed_bounded h v 0).moment ν₀)))
  filter_upwards [hc,hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hf hu'
  have hu₀ : 0 < u := hu'
  let x := p.observedMode 0 w
  let y := p.observedMode 0 (w+u • v)
  let z := p.fixedMode h v 0 u
  have hm := p.mode_lp 0 w
  have hm' := p.mode_lp 0 (w+u • v)
  have hm'' := hf.2.2.2
  have hp := (h₁ hf.1 h 0).2
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hp
  have hy : variance (y-x) ν₀ ≤ C*(u^2*‖v‖^2) :=
    (variance_le_expectation_sq (hm'.sub hm).aestronglyMeasurable).trans hp
  have hz : variance (z-x) ν₀ ≤ D*u^2 :=
    (variance_le_expectation_sq (hm''.sub hm).aestronglyMeasurable).trans hf.2.2.1
  have hs : |variance (y-x) ν₀ - variance (z-x) ν₀| ≤ ε*u := by
    have hh := mul_le_mul_of_nonneg_right hf.2.1.le hu₀.le
    have hh' := mul_nonneg (mul_nonneg hC (sq_nonneg ‖v‖)) (sq_nonneg u)
    have hh'' := mul_nonneg hD (sq_nonneg u)
    apply abs_le.mpr
    constructor <;> linarith only [hy,hz,hh,hh',hh'',variance_nonneg (y-x) ν₀,variance_nonneg (z-x) ν₀]
  rw [variance_split hm hm' hm'' hu₀.ne']
  refine (abs_add_le ..).trans ((add_le_add ?_ hs).trans_eq
    (by ring : 2*u*ε+ε*u = 3*ε*u))
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*u)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Shot
end Gauge
end Critical.Shield.Method.Vary
