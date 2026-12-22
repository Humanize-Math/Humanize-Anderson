import Critical.MeterSensorJoin

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory Even
open Shield.Method.Vary.Gauge.Room
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance duoJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 520000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c d s θ A B D : ℝ} {p : Ends}
  {X Y : (ℕ → Ω) → ℂ} {U V : Tap → Slot (ℕ → Ω)}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Shield.Alarm.OffBall Tangent.Even.Pieces
variable [StandardBorelSpace Ω] {S : Set (ℕ → Ω)}

omit [StandardBorelSpace Ω] in
/-- Lift a fourth moment on the safe set to the whole tape. -/
theorem continued_entry {T D₀ C : ℝ} (hs : MeasurableSet S)
    (hp : (ν₀).real Sᶜ ≤ Real.exp (-128*T)) (hb : Bound (ν₀) 128 X D₀)
    (h : Capped ((ν₀).restrict S) 4 X C)
    (hC : C + D₀*Real.exp (-(31*T)) ≤ A) : Bound (ν₀) 4 X A := by
  have he : Bound (ν₀) 4 (Sᶜ.indicator X) (D₀*Real.exp (-(31*T))) := by
    refine ((hb.shorten (by decide : 4 ≤ 128) (by decide) _).indicator hs.compl).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(4:ℕ)-1/(128:ℕ))).trans_eq ?_) hb.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  have hd := (h.bound (hb.measured.mono_measure Measure.restrict_le_self)).indicator hs
  have hk := (hd.add he (by decide)).mono hC
  change Bound (ν₀) 4 (S.indicator X + Sᶜ.indicator X) A at hk
  rwa [Set.indicator_self_add_compl] at hk

/-- Pair the samples only where both inverses are safe. The discarded part
is controlled by the original unconditioned moment, once per tape. -/
theorem JointWindow.recover {T D₀ : ℝ} (j : JointWindow W S X p N θ c d s (A/2))
    (hs : MeasurableSet S) (hp : (ν₀).real Sᶜ ≤ Real.exp (-128*T))
    (hb : Bound (ν₀) 128 X D₀) (h : Capped ((ν₀).restrict S) 4 X (A/4))
    (hC : 16*D₀*Real.exp (-(31*T)) ≤ A*Real.exp (-(300*N)))
    (hn : 0 ≤ N) : Window W X p N θ c d s A := by
  have ha : 0 ≤ A := by linarith only [h.pos]
  have hl (R : ℝ) : 16*D₀*Real.exp (-(31*T)) ≤ A*loss N c d s R :=
    hC.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hn _) (Real.exp_pos _).le)) ha)
  have he := mul_nonneg hb.pos (Real.exp_pos (-(31*T))).le
  constructor
  · have hm := mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (by linarith only [hn]
      : -(300*N) ≤ 0))
    exact continued_entry hs hp hb h (by linarith only [ha,hC,hm])
  · intro R hR hd
    exact (continued_entry hs hp hb (j.long R hR hd) (by
      linarith only [hl R,he,hC])).capped
  intro R hR
  refine Twin.bounded_window (hm:=(rawInfo W (Metric.closedBall p.1 R)).le) hb hs hp
    (by linarith only [hl R]) ((j.diagonal R hR).mono ?_)
  linarith only [hl R,hC,he]

end Critical.Tangent.Cubic.Warm
