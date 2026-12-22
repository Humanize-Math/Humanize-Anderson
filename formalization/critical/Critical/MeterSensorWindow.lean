import Critical.MeterSensorClipping
import Critical.TangentThermalExclusion
import Critical.TangentSlotBill
import Critical.TangentFlowPulseWindow

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory Even
open Shield.Method.Vary.Gauge.Room
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance sensorBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 520000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c d s θ A B D : ℝ} {p : Ends}
  {X Y : (ℕ → Ω) → ℂ} {U V : Tap → Slot (ℕ → Ω)}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The probability loss needed to replace a conditional pair of full responses
by a bounded local test. Each of the two discarded tapes is paid for. -/
theorem twin_charge {h H : ℝ} (nh : 0 ≤ h) (ha : 1 ≤ A) (hh : 0 ≤ H) :
    4*(24*Real.exp A^28*(3*Real.exp ((2*h+60)*A)*H))*
      Real.exp (-(31*(32*(h+512)*A/128))) ≤ (Real.exp (-320*A)*H)/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  have he : 1152 ≤ Real.exp (1200*A) := by
    linarith only [Real.add_one_le_exp (1200*A),ha]
  calc
    _ = 1152 * (Real.exp A^28*Real.exp ((2*h+60)*A)*
        Real.exp (-(31*(32*(h+512)*A/128)))) * H := by ring
    _ ≤ Real.exp (1200*A) * (Real.exp A^28*Real.exp ((2*h+60)*A)*
        Real.exp (-(31*(32*(h+512)*A/128)))) * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hh
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hh
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [ha,mul_nonneg nh (zero_le_one.trans ha)]

open Shield.Alarm.OffBall Tangent.Even.Pieces

/-- Two estimates of the actual kernel on the set where both tracks exist.
The test for the second estimate retains exactly the noise in the ball. -/
structure JointWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    [StandardBorelSpace Ω] (S : Set (ℕ → Ω)) (X : (ℕ → Ω) → ℂ) (p : Ends)
    (N θ c d s A : ℝ) : Prop where
  long : ∀ R ≥ zone N d θ s, 2*R ≤ dist p.1 p.2 →
    Capped ((ν₀).restrict S) 4 X (A * loss N c d s R)
  diagonal : ∀ R ≥ zone N d θ s,
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => X z.1 - X z.2) (A * loss N c d s R/4)

variable [StandardBorelSpace Ω] {S : Set (ℕ → Ω)}

theorem JointWindow.localize {h g H : ℝ}
    (j : JointWindow W S X p N θ c d s (insertionRate N*g^2*H/s^3/4))
    (hs : MeasurableSet S) (hx : AEStronglyMeasurable (S.indicator X) (ν₀))
    (hb : Capped (ν₀) 128 (S.indicator X)
      (24*Real.exp A^28*(3*Real.exp ((2*h+60)*A)*H)))
    (hp : (ν₀).real Sᶜ ≤ Real.exp (-(32*(h+512))*A))
    (nh : 0 ≤ h) (hn : 1 ≤ N) (hl : N ≤ A)
    (hg : 1 ≤ g*A) (ht : 0 < s) (hu : s ≤ 1) (hh : 0 ≤ H) :
    SlotLocal W (S.indicator X) p N θ c d s (insertionRate N*g^2*H/s^3/4) := by
  constructor
  · intro R hR hd
    obtain ⟨Y,hY,he⟩ := j.long R hR hd
    refine ⟨S.indicator Y,hY.indicator hs,?_⟩
    filter_upwards [(ae_restrict_iff' hs).mp he] with z hz
    by_cases hw : z ∈ S
    · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hw]
      exact hz hw
    rw [Set.indicator_of_not_mem hw,Set.indicator_of_not_mem hw,norm_zero]
  · intro R hR
    let T := 32*(h+512)*A/128
    have hc := twin_charge nh (hn.trans hl) hh
    have hd := (exclusion_rates (c:=c) (d:=d) hn hl hg ht hu hh).2 R
    refine Twin.bounded_window (hm:=(rawInfo W (Metric.closedBall p.1 R)).le)
      (T:=T) (hb.bound hx) hs ?_ (hc.trans (div_le_div_of_nonneg_right hd (by norm_num))) ?_
    · simpa only [show -128*T = -(32*(h+512))*A by unfold T;ring] using hp
    refine (j.diagonal R hR).major ?_
    filter_upwards [ae_restrict_mem (hs.prod hs)] with z hz
    rw [Set.indicator_of_mem hz.1,Set.indicator_of_mem hz.2]

end Critical.Tangent.Cubic.Warm
