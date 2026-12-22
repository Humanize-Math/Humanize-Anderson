import Critical.TangentFlowPulseDark
import Critical.TangentFlowPulseWindow
import Critical.TangentFlowSpacePairCosts
import Critical.AnnulusEvenCore
import Critical.AnnulusEvenExcess

/-! Eighth moments suffice for the jump of a marked heat column.
The exceptional part is paid by Hölder only, so no additional off-diagonal
conditional independence is assumed for the difference. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory Even
open Shield.Method.Vary.Gauge.Room
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance thermalWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c d s θ A B D : ℝ} {p : Ends}
  {X Y : (ℕ → Ω) → ℂ} {U V : Tap → Slot (ℕ → Ω)}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The entry at radius s carries the full eighth moment. Only the distant
part and the approximation by local samples require the smaller rate B. -/
structure MarkedWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (N θ c d s A B : ℝ) : Prop where
  entry : Bound ν₀ 8 X (A/2)
  localize : SlotLocal W X p N θ c d s (B/2)

theorem MarkedWindow.direction (h : MarkedWindow W X p N θ c d s A B)
    (hn : 0 ≤ N) (hab : B/2 ≤ A) : Window W X p N θ c d s A := by
  have he (r : ℝ) : B/2*loss N c d s r ≤ A*loss N c d s r :=
    mul_le_mul_of_nonneg_right hab (by unfold loss; positivity)
  refine ⟨h.entry.limit (by decide),fun r hr hd => (h.localize.long r hr hd).mono (he r),?_⟩
  intro r hr
  obtain ⟨Z,hZ,hz,he'⟩ := h.localize.keep r hr
  exact ⟨Z,hZ,hz,he'.mono (he r)⟩

theorem MarkedWindow.sub (hx : MarkedWindow W X p N θ c d s A B)
    (hy : MarkedWindow W Y p N θ c d s A B)
    {E : Set (ℕ → Ω)} (he : MeasurableSet E)
    (hh : Capped ν₀ 4 (Eᶜ.indicator (X-Y)) D)
    (hcost : A*((ν₀).real E)^(1/8:ℝ)+D ≤ B/2) :
    Window W (X-Y) p N θ c d s B := by
  have hk : Bound ν₀ 8 (X-Y) A :=
    (hx.entry.sub hy.entry (by decide)).mono (by linarith)
  have hc := (hk.shorten (by decide : 4 ≤ 8) (by decide) E).indicator he
  rw [show (1:ℝ)/(4:ℕ)-1/(8:ℕ) = 1/8 by norm_num] at hc
  refine (hx.localize.jump hy.localize).window ?_
  have h₀ : Capped ν₀ 4 (X-Y) (A*((ν₀).real E)^(1/8:ℝ)+D) :=
    hc.capped.split hh (by decide) (.of_forall fun z => by
      by_cases hz : z ∈ E <;> simp [hz])
  exact (h₀.mono hcost).bound hk.measured

omit [MeasurableSpace Ω] in
theorem rotatedSwitch_entire (X Y : Tap → Slot (ℕ → Ω)) (l : Tap) :
    (rotatedSwitch Set.univ X Y U V l).tangent = (V l).tangent - (U l).tangent := by
  funext z
  exact rotatedGap_safe (Set.mem_univ _)

end Critical.Tangent.Cubic.Warm

