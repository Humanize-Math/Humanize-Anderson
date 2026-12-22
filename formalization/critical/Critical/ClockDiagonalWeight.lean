import Critical.ClockDiagonalPrice
import Critical.ClockDiagonalPair

/-! Quadratic bounds for a physical secant, also with a centered zero-mode weight. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



include h b in
theorem mode_range (k : Grid 4) (z : ℕ → Ω) : |p.observedMode k w z| ≤ X^5 := by
  have hd : ‖(c₀).b.V z‖ ≤ X^2 := (h.bounded p.bound _).trans b.spread
  have he : ‖(c₀).G z‖ ≤ 1 := by
    refine (c₀).solve z |>.choose_spec.2.trans ?_
    have ht := time_small b
    change RealAxis.HeatSymbol.time (-(-N/100))/β ≤ 1
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ht
  rw [p.mode_eq k h]
  refine (obs_cost _ _).trans ((norm_add_le _ _).trans ((add_le_add
    (by rw [norm_neg]; exact hd : ‖-(c₀).b.V z‖ ≤ X^2)
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hd he (norm_nonneg _) (sq_nonneg _))) hd (norm_nonneg _) (by positivity)))).trans ?_))
  have hx := b.account.pos
  rw [pow_succ X 4]
  linarith only [mul_le_mul_of_nonneg_right b.big (by positivity : 0 ≤ X^4),
    pow_le_pow_right₀ b.account.one (by decide : 2 ≤ 4),one_le_pow₀ b.account.one (n:=4)]

def diagCenteredMode (w : Input) (z : ℕ → Ω) :=
  p.observedMode 0 w z - ∫ u, p.observedMode 0 w u ∂ν₀

theorem centered_meas (w : Input) : Measurable (p.diagCenteredMode w) :=
  (p.mode_meas 0 w).sub measurable_const

include h b in
theorem centered_bound (z : ℕ → Ω) : |p.diagCenteredMode w z| ≤ X^6 := by
  have hh : |∫ z, p.observedMode 0 w z ∂ν₀| ≤ X^5 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => ?_) : ∀ᵐ u ∂ν₀, ‖p.observedMode 0 w u‖ ≤ X^5)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact p.mode_range h b 0 u
  rw [diagCenteredMode]
  have hx := b.account.pos
  exact (abs_sub ..).trans ((add_le_add (p.mode_range h b _ z) hh).trans (by
    linarith only [mul_le_mul_of_nonneg_right b.big (by positivity : 0 ≤ X^5),one_le_pow₀ b.account.one (n:=5)]))

variable {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

include b in
theorem weighted_cost (ha : N ≤ A) (hk : lowProbe k) (hf : ∀ z, |F z| ≤ X^8)
    (f : g.Room (w+θ • v)) (hs : Secure (c₀).b t₀
      (kinetic w.2.1+θ • kinetic v.2.1) (2*(t₀/β))) (z : ℕ → Ω) :
    |F z*(p.observedMode k (w+θ • v) z - p.fixedMode h v k θ z)| ≤
      (X^16 * Real.exp (historyExponent m*A)) * charge X f h z := by
  let d := f.contact p.bound p.arc
  let x := kinetic w.2.1+θ • kinetic v.2.1
  let U := reaction d.b t₀ x z
  let V := reaction (c₀).b t₀ x z
  let T := Real.exp (historyExponent m*A) * charge X f h z
  have hp := b.account.pos
  have hl := dist_nonneg.trans (covers_dist b.account f h z)
  have ht : 0 ≤ T := by unfold T; positivity
  have hv : ‖U-V‖ ≤ X^3*T := p.transformed h b f rfl hs z
  have hx : ‖x‖ ≤ 1/8 := (room_small f).le
  have hu : |(obs k) U - (obs k) V| ≤ X^3*T := by
    rw [← map_sub]
    exact (obs_cost k _).trans hv
  rw [p.mode_read f]
  change |F z * (Meter.diagonal (torusOperatorMode 1 k) (refSum t₀ x k) U -
    Meter.diagonal (torusOperatorMode 1 k) (refSum t₀ x k) V)| ≤ _
  rw [Meter.diagonal,Meter.diagonal,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_mul,abs_pow]
  refine (mul_le_mul (hf z) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
    (ref_bound b ha hk hx) 2) hu (abs_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b.account.one
    (by decide : 15 ≤ 16)) ht
  exact le_trans (le_of_eq (show _ = X^15*T by ring)) (h₁.trans_eq (by unfold T; ring))

include b in
theorem weighted_square (ha : N ≤ A) (hk : lowProbe k) (hm : Measurable F)
    (hf : ∀ z, |F z| ≤ X^8)
    (f : g.Room (w+θ • v)) (hs : Secure (c₀).b t₀
      (kinetic w.2.1+θ • kinetic v.2.1) (2*(t₀/β)))
    (hm' : Measurable (p.fixedMode h v k θ))
    (hr : 0 < R) (hr' : R ≤ 1)
    (hu : RollingNoise.Box.Fits R f.indexScale) (hv : RollingNoise.Box.Fits R h.indexScale) :
    let Ψ (z : ℕ → Ω) := F z * (p.observedMode k (w+θ • v) z - p.fixedMode h v k θ z)
    Integrable (fun z => Ψ z^2) ν₀ ∧
      (∫ z, Ψ z^2 ∂ν₀) ≤ X^46 * Real.exp (historyExponent m*A)^2 * dist (w+θ • v) w ^ 2 := by
  intro Ψ
  obtain ⟨hi,hd⟩ := charge_second b.account f h hr hr' hu hv
  let H := X^16 * Real.exp (historyExponent m*A)
  have hb (z : ℕ → Ω) : Ψ z ^ 2 ≤ H^2*charge X f h z^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (p.weighted_cost h b ha hk hf f hs z) _
  have hx : Integrable (fun z => Ψ z ^ 2) ν₀ := by
    refine (hi.const_mul (H^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact ((hm.mul ((p.mode_meas k (w+θ • v)).sub hm')).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hx,(integral_mono hx (hi.const_mul (H^2)) hb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by unfold H; ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
