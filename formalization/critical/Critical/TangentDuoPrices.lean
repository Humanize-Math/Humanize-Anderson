import Critical.TangentDuoJoint

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory Even
open Shield.Method.Vary.Gauge.Room
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance duoJointSafeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 520000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c d s θ A B D : ℝ} {p : Ends}
  {X Y : (ℕ → Ω) → ℂ} {U V : Tap → Slot (ℕ → Ω)}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Shield.Alarm.OffBall Tangent.Even.Pieces
variable [StandardBorelSpace Ω] {S : Set (ℕ → Ω)}


/-- Only the safe observations and their common-noise differences enter
this criterion. There is no requested estimate on a jump in the observation. -/
structure TerminalPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (S : Set (ℕ → Ω)) (X : (ℕ → Ω) → ℂ) (p : Ends)
    (N θ c d t H : ℝ) : Prop where
  entry : Capped ((ν₀).restrict S) 4 X (reach N*H/t^3/4)
  pair : JointWindow W S X p N θ c d t (reach N*H/t^3/2)

theorem TerminalPrices.window {h H : ℝ} (j : TerminalPrices W S X p N θ c d s H)
    (hs : MeasurableSet S) (hp : (ν₀).real Sᶜ ≤ Real.exp (-(32*(h+512))*A))
    (eq : ∀ z ∈ S, Y z = X z)
    (hb : Bound (ν₀) 128 Y (24*Real.exp A^28*(3*Real.exp ((2*h+60)*A)*H)))
    (hn : 1 ≤ N) (ha : N ≤ A) (hl : 0 < s) (hu : s ≤ 1) (nh : 0 ≤ h) (hh : 0 ≤ H) :
    Window W Y p N θ c d s (reach N*H/s^3) := by
  let T := 32*(h+512)*A/128
  have he : ∀ᵐ z ∂(ν₀).restrict S, ‖Y z‖ ≤ ‖X z‖ := by
    filter_upwards [ae_restrict_mem hs] with z hz
    exact (congrArg norm (eq z hz)).le
  have hy : JointWindow W S Y p N θ c d s (reach N*H/s^3/2) := by
    refine ⟨fun R hR hd => (j.pair.long R hR hd).major he,?_⟩
    intro R hR
    apply (j.pair.diagonal R hR).major
    filter_upwards [ae_restrict_mem (hs.prod hs)] with z hz
    rw [eq z.1 hz.1,eq z.2 hz.2]
  refine hy.recover (T:=T) hs ?_ hb (j.entry.major he) ?_ (zero_le_one.trans hn)
  · simpa only [show -128*T = -(32*(h+512))*A by unfold T;ring] using hp
  have hc := twin_charge nh (hn.trans ha) hh
  have ht : H ≤ reach N*H/s^3 :=
    (le_mul_of_one_le_left hh (show 1 ≤ reach N from Real.one_le_rpow hn (by norm_num))).trans
      (le_div_self (by unfold reach;have := zero_le_one.trans hn;positivity)
        (pow_pos hl _) (pow_le_one₀ hl.le hu))
  calc
    _ ≤ Real.exp (-320*A)*H := by unfold T; linarith only [hc]
    _ ≤ _ := by
      rw [mul_comm (Real.exp (-320*A))]
      exact mul_le_mul ht (Real.exp_le_exp.mpr (by linarith only [ha,hn]))
        (Real.exp_pos _).le (hh.trans ht)

end Critical.Tangent.Cubic.Warm
