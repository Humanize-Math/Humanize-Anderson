import Critical.TransitArcLegExterior

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegSplitSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}


local notation "μ₂" => (Measure.prod μ₀ μ₀)



open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

def rawPart (h : MeasurableSet S) (f : RealTorusL2) : RawTest S := by
  refine ⟨((Lp.memLp f).indicator h).toLp _,?_⟩
  filter_upwards [((Lp.memLp f).indicator h).coeFn_toLp] with x hx he
  simp [hx,he]

theorem rawPart_sum (h : MeasurableSet S) (f : RealTorusL2) :
    (rawPart h f).val + (rawPart h.compl f).val = f := by
  apply Lp.ext
  have he : ⇑(rawPart h f).val =ᵐ[vol₀] S.indicator f := ((Lp.memLp f).indicator h).coeFn_toLp
  have he' : ⇑(rawPart h.compl f).val =ᵐ[vol₀] Sᶜ.indicator f := ((Lp.memLp f).indicator h.compl).coeFn_toLp
  filter_upwards [he,he',Lp.coeFn_add (rawPart h f).val (rawPart h.compl f).val]
    with x hx hx' h₀
  rw [h₀,Pi.add_apply,hx,hx']
  by_cases hm : x ∈ S <;> simp [hm]

def joinedNoise (h : MeasurableSet S) (z : splitNoise S) : localNoise univ :=
  fun i => z.1 (i.1,rawPart h i.2.val)+z.2 (i.1,rawPart h.compl i.2.val)

theorem joined_meas (h : MeasurableSet S) : Measurable (joinedNoise h) :=
  measurable_pi_lambda _ fun _ =>
    ((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)

theorem joined_coordinate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (h : MeasurableSet S) (i : ℕ × RawTest univ) :
    ∀ᵐ z ∂μ₀, joinedNoise h (splitSample W S (z,z)) i = rawRead W univ z i := by
  let V := Seed.copy W i.1
  let u := (rawPart h i.2.val).val
  let v := (rawPart h.compl i.2.val).val
  have hs : V.linearIsometry i.2.val = V.linearIsometry u + V.linearIsometry v :=
    (congrArg V.linearIsometry (rawPart_sum h i.2.val).symm).trans (map_add _ _ _)
  have he := V.linearIsometry_coeFn i.2.val
  rw [hs] at he
  filter_upwards [V.linearIsometry_coeFn u,V.linearIsometry_coeFn v,
    Lp.coeFn_add (V.linearIsometry u) (V.linearIsometry v),he] with z h₁ h₂ h₃ h₄
  change V.evaluate u z + V.evaluate v z = V.evaluate i.2.val z
  rw [← h₁,← h₂,← h₄,h₃,Pi.add_apply]

end Critical.LinearFlow.Meter
