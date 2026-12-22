import PaperAlignment.PrefixArc

/-! Continuation through one interval at a prescribed observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance prefixGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator} {N : ℝ}

def growth (K D : ℝ) := 4*(1+2*K*D)

theorem growth_ge {K : ℝ} (hk : 0 < K) (hd : 0 < D) : 1 ≤ growth K D := by
  unfold growth
  linarith only [mul_pos hk hd]

theorem ThermalAdvance.once [IsProbabilityMeasure μ] {K : ℝ} (hk : 0 < K) (h : ThermalAdvance K)
    {M : RealAxis.HeatSymbol} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hM : M = matrixHeat G hG)
    (hab : a ≤ b) (hl : b-a ≤ 1) (ht : radiusTime b ≤ 2*radiusTime a)
    (hu : Real.exp b ≤ 1) (hπ : 2*Real.pi*Real.exp b ≤ 1)
    (he : ∀ z, U z-V z = V z*links M a b*U z)
    (hm : ∀ f, Measurable (fun z => V z f)) (hn : ∀ f, Measurable (fun z => U z f))
    (hv : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ)
    (hv' : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ radiusTime a/16)
    (hA : 0 ≤ A) (hD : 0 < D) (hN : 0 < N) (hB : 0 < B)
    (hV : Band μ hs₀ (Real.exp a) V N A B)
    (hU : ∀ p, Entries μ p hs₀ (Real.exp a) U D) :
    Band μ hs₀ (Real.exp a) U N (growth K D*A) (growth K D*B) := by
  intro p hp
  have h₀ := budget_pos hN hA hB p
  have h₁ := budget_pos hN hA hB (2*p)
  have h₂ : 0 < 2*p := Nat.mul_pos (by decide) hp
  have h₃ := h (μ := μ) (V := V) (U := U) hG hM hab hl ht hu hπ he hm hn hv hv'
    hs₀ hs₁ h₁ hD hp (hV _ h₂) (hU _)
  have h₄ := (hV p hp).add h₃ (Real.exp_pos _) hp (by positivity)
    (by positivity) hn (fun z => by rw [add_comm,sub_add_cancel])
  refine h₄.mono (Real.exp_pos _) (by positivity) ?_
  rw [show budget N (growth K D*A) (growth K D*B) p =
    growth K D*budget N A B p by unfold budget; ring]
  unfold growth
  linarith only [mul_le_mul_of_nonneg_left (budget_double hN hA hB.le p)
    (by positivity : 0 ≤ K*D)]

theorem Band.pulse {s : ℝ} {hs : 0 < s} {T : Z → UnitTorusOperator}
    (h : Band μ hs w V N A B) (hw : 0 < w) (hN : 0 < N)
    (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 ≤ D) (hd : D ≤ B)
    (hm : ∀ f, Measurable fun z => T z f) (he : ∀ z, T z = V z + U z)
    (hU : ∀ p : ℕ, 0 < p → Entries μ p hs w U (D*((1+p)/N))) :
    Band μ hs w T N (8*A) (8*B) := by
  intro p hp
  have h₀ := budget_pos hN hA hB p
  have h₁ : D*((1+(p:ℝ))/N) ≤ budget N A B p :=
    le_add_of_nonneg_of_le hA (mul_le_mul hd (le_add_of_nonneg_left (by positivity))
      (by positivity) hB.le)
  refine ((h p hp).add (hU p hp) hw hp h₀.le (by positivity) hm he).mono hw (by positivity) ?_
  rw [show budget N (8*A) (8*B) p = 8*budget N A B p by unfold budget; ring]
  linarith only [h₁]

end Critical.Shield.Alarm.OffBall.Source.Arc
