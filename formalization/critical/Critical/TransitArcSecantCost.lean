import Critical.TransitArcWeight

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDifferenceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

theorem harmonicSecant_meas (v : Input) (k : Grid 4) (t : ℝ) :
    Measurable (p.harmonicSecant w v k t) :=
  ((p.harmonic_meas k _).sub (p.harmonic_meas k _)).div_const _

include b in
theorem harmonic_secants (ha : -A ≤ y) (hs : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : ‖v‖ ≤ Real.exp (10*A)) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^6) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      Integrable (fun z => (F z*p.harmonicSecant w v k u z)^2) ν₀ ∧
      (∫ z, (F z*p.harmonicSecant w v k u z)^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
  obtain ⟨R,hr,hr',he⟩ := scale_window hw.self_of_nhds
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  filter_upwards [(ht.eventually (hw.and he)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hh hu
  obtain ⟨f,hh⟩ := hh
  obtain ⟨hi,hd⟩ := p.harmonic_weight_square f b hw.self_of_nhds ha hs hk hm hf
    hr hr' (hh f) (he.self_of_nhds hw.self_of_nhds)
  simp only [harmonicSecant,← mul_div_assoc,div_pow]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_div_assoc]
  have hc' : u^2 * ‖v‖^2 / u^2 = ‖v‖^2 :=
    mul_div_cancel_left₀ _ (pow_ne_zero _ (show (0:ℝ) < u from hu).ne')
  rw [hc',b.ambient]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have ht' : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right ht' s.pos.le]


end Shot
end Gauge
end Critical.Shield.Method.Vary
