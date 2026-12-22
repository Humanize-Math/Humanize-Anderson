import Critical.TangentFlowPulseAdvance
import Critical.JointCellWindow

/-! Stability at an earlier heat time on each smooth arc and at each jump. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance tangentPulseUpdateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator} {N : ℝ}

theorem Lateral.update [IsProbabilityMeasure μ] {K : ℝ} (hk : 1 ≤ K) (h : Lateral K)
    {M : RealAxis.HeatSymbol} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hM : M = matrixHeat G hG)
    {u : ℝ} (hua : u ≤ a) (hab : a ≤ b) (hl : b-a ≤ 1) (ht : radiusTime b ≤ 2*radiusTime u)
    (hu : Real.exp b ≤ 1) (hπ : 2*Real.pi*Real.exp b ≤ 1)
    (he : ∀ z, U z-V z = V z*links M a b*U z)
    (hm : ∀ f, Measurable (fun z => V z f)) (hn : ∀ f, Measurable (fun z => U z f))
    (hv : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ)
    (hv' : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hA : 0 < A) (hD : 0 < D) (hN : 1 ≤ N)
    (hV : Rates μ (Force.peeling u) (Real.exp u) V N A)
    (hU : ∀ p, Entries μ p (Force.peeling u) (Real.exp u) U D) :
    Rates μ (Force.peeling u) (Real.exp u) U N (upgrade K A D) := by
  have hK := zero_lt_one.trans_le hk
  intro p hp
  have h₀ := Scale.pos hN p
  have h₁ := Scale.pos hN (2*p)
  have h₂ : 0 < 2*p := Nat.mul_pos (by decide) hp
  have h₃ := h (μ := μ) (V := V) (U := U) hG hM hua hab hl ht hu hπ he hm hn hv hv'
    (mul_pos hA h₁) hD hp (hV _ h₂) (hU _)
  have h₄ := (hV p hp).add h₃ (Real.exp_pos _) hp (by positivity)
    (by positivity) hn (fun z => by rw [add_comm,sub_add_cancel])
  refine h₄.mono (Real.exp_pos _) (by positivity) ?_
  unfold upgrade
  linarith only [mul_le_mul_of_nonneg_left (Scale.double hN p)
    (by positivity : 0 ≤ K*A*D)]

theorem Rates.mono {hs : 0 < s} (h : Rates μ hs w V N A)
    (hw : 0 < w) (hN : 1 ≤ N) (ha : 0 ≤ A) (hab : A ≤ B) :
    Rates μ hs w V N B :=
  fun p hp => (h p hp).mono hw (mul_nonneg ha (Scale.pos hN p).le)
    (mul_le_mul_of_nonneg_right hab (Scale.pos hN p).le)

theorem Rates.insert [IsProbabilityMeasure μ] {hs : 0 < s} (h : Rates μ hs w V N A)
    (hw : 0 < w) (hr : w ≤ t) (ht : t ≤ 2*w)
    (hN : 1 ≤ N) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hm : ∀ f, Measurable fun z => (U z - V z) f)
    (hm' : ∀ f, Measurable fun z => U z f)
    (he : ∀ z f, unitTorusL2Conjugation ((U z-V z) f) =
      (U z-V z) (unitTorusL2Conjugation f))
    (hjump : Source.Moments μ id (Source.raw hs ∘ fun z => U z-V z) t N B 8)
    (hU : ∀ p, Entries μ p hs w U D) :
    Rates μ hs w U N (4*(A+2^16*B)+D) := by
  intro p hp
  have h₀ := Scale.pos hN p
  rcases le_total (Scale.price N p) 1 with h₁|h₁
  · have hh : Entries μ p hs w (fun z => U z-V z) (2^16*B*Scale.price N p) := by
      have hh := of_point (hw.trans_le hr) hN hb hm he hjump hp h₁
      intro x y
      have hu := weight_pos (hw.trans_le hr) x y
      have hv := weight_pos hw x y
      refine (hh x y).mono (by positivity) ?_
      refine le_trans (mul_le_mul (weight_compare hw (hw.trans_le hr) ht x y)
        (div_le_div_of_nonneg_left (mul_nonneg hb h₀.le) (by positivity)
          (pow_le_pow_left₀ hw.le hr 6)) (by positivity) (by positivity)) ?_
      exact (le_of_eq (by ring))
    exact ((h p hp).add hh hw hp (by positivity) (by positivity) hm'
      (fun z => by rw [add_comm,sub_add_cancel])).mono hw (by positivity)
        (by linarith only [mul_nonneg hd h₀.le])
  · exact (hU p).mono hw hd ((le_mul_of_one_le_right hd h₁).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h₀.le))

end Critical.Shield.Alarm.OffBall.Source.Arc

