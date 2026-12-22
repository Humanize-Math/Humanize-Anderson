import Critical.TransitTangentRegular
import Critical.TransitLensRegular
import Critical.MeterExponent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentLargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open RealAxis.HeatSymbol
open Critical.Budget

structure Large (s : Gauge W φ m B A) (X Z : ℝ) : Prop where
  charges : Seed.View.Charges q A Z
  account : s.Account X
  big : 1000000 ≤ X
  kernel : ∀ F G : Operator, dist (kernel16 F) (kernel16 G) ≤ X*‖F-G‖
  spread : q.setup.potential/s.startTime ≤ X^2
  screen : time (-(-Critical.Budget.a*Z)) ≤ β
  damp : Lens.dampRate Z ≤ 1
  damping : ((Lens.dampRate Z)⁻¹)^2 ≤ X

private theorem reserve_large (g : Gauge W φ m B A)
    (hA : q.setup.potential*(8*((2+1)+B+1)) ≤ A) :
    q.setup.potential/g.startTime ≤ Real.exp (2*A)^2 := by
  have he := (g.border g 0 le_rfl (Nat.lt_floor_add_one _).le).first
  rw [he,div_div_eq_mul_div,div_le_iff₀ (Real.exp_pos _),← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  refine hA.trans ((show A ≤ Real.exp A by linarith only [Real.add_one_le_exp A]).trans
    (Real.exp_le_exp.mpr ?_))
  linarith only [Nat.floor_le g.pos.le,g.large]

theorem large_tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ Z : ℝ in atTop, ∀ A ∈ Icc Z (4*Z), ∀ s : Gauge W φ m B A,
      s.Large (Real.exp (2*A)) Z := by
  obtain ⟨C,hC,hc,_⟩ := RealAxis.kernel16_bounds
  obtain ⟨T,hT⟩ := eventually_atTop.mp (account W φ m B)
  filter_upwards [Seed.View.charges q hb,eventually_ge_atTop T,eventually_ge_atTop C,
    eventually_ge_atTop (1000000:ℝ),
    eventually_ge_atTop (q.setup.potential*(8*((2+1)+B+1))),
    eventually_ge_atTop (-100*Real.log β)] with Z hz ht h₁ h₂ h₃ h₄ A hA g
  have he : A ≤ Real.exp (2*A) := by linarith only [g.pos,Real.add_one_le_exp (2*A)]
  have hw := (hz A hA).pos
  refine ⟨hz A hA,hT A (ht.trans hA.1) g,(h₂.trans hA.1).trans he,?_,
    reserve_large g (h₃.trans hA.1),?_,?_,?_⟩
  · intro F G
    exact (hc F G).trans (mul_le_mul_of_nonneg_right ((h₁.trans hA.1).trans he) (norm_nonneg _))
  · rw [time,← Real.exp_nat_mul,← Real.exp_log q.beta,Real.exp_le_exp]
    unfold Critical.Budget.a
    push_cast
    linarith only [h₄,hw]
  · rw [Lens.dampRate,Real.exp_le_one_iff]
    unfold tau Critical.Budget.a
    linarith only [hw]
  rw [Lens.dampRate,← Real.exp_neg,← Real.exp_nat_mul,Real.exp_le_exp]
  unfold tau Critical.Budget.a
  push_cast
  linarith only [hw,hA.1]

end Gauge
end Critical.Shield.Method.Vary
