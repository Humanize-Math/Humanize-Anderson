import Critical.TangentThermalExclusion

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory Even
open Shield.Method.Vary.Gauge.Room
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance thermalKeepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c d s θ A B D : ℝ} {p : Ends}
  {X Y : (ℕ → Ω) → ℂ} {U V : Tap → Slot (ℕ → Ω)}

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- Only responses on the differentiability set are needed. This is
formulated using a measurable majorant, which also handles nonmeasurable
representatives of derivatives. -/
structure KeptWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : (ℕ → Ω) → ℂ) (p : Ends) (N θ c d s A B : ℝ) : Prop where
  entry : Capped ν₀ 8 X (A/4)
  localize : SlotLocal W X p N θ c d s (B/4)

theorem KeptWindow.join (h : KeptWindow W Y p N θ c d s A B)
    (hx : AEStronglyMeasurable X ν₀) (hD : Capped ν₀ 8 (X-Y) D)
    (ha : D ≤ A/4) (hb : ∀ R, D ≤ B/4*loss N c d s R) :
    MarkedWindow W X p N θ c d s A B := by
  have hr : Capped ν₀ 4 (X-Y) D := by
    obtain ⟨f,hf,he⟩ := hD
    exact ⟨f,hf.limit (by decide),he⟩
  have hu : ∀ᵐ z ∂ν₀, ‖X z‖ ≤ ‖(X-Y) z‖ + ‖Y z‖ := .of_forall fun z => by
    simpa only [Pi.sub_apply,sub_add_cancel] using norm_add_le ((X-Y) z) (Y z)
  refine ⟨((hD.split h.entry (by decide) hu).mono (by linarith only [ha])).bound hx,?_,?_⟩
  · intro R hR hdist
    exact (hr.split (h.localize.long R hR hdist) (by decide) hu).mono
      (by linarith only [hb R])
  · intro R hR
    obtain ⟨Z,hZ,hz,he⟩ := h.localize.keep R hR
    refine ⟨Z,hZ,hz,?_⟩
    rw [show X-Z = X-Y + (Y-Z) by abel]
    exact (hr.add he (by decide)).mono (by linarith only [hb R])

theorem KeptWindow.restore {g H : ℝ}
    (h : KeptWindow W Y p N θ c d s (reach N*H/s^3) (insertionRate N*g^2*H/s^3))
    (hx : AEStronglyMeasurable X ν₀) (he : Capped ν₀ 8 (X-Y) (Real.exp (-320*A)*H))
    (hn : 1 ≤ N) (hl : N ≤ A) (hg : 1 ≤ g*A)
    (hs : 0 < s) (hu : s ≤ 1) (hh : 0 ≤ H) :
    MarkedWindow W X p N θ c d s (reach N*H/s^3) (insertionRate N*g^2*H/s^3) := by
  obtain ⟨ha,hb⟩ := exclusion_rates (c:=c) (d:=d) hn hl hg hs hu hh
  exact h.join hx he ha hb

end Critical.Tangent.Cubic.Warm
