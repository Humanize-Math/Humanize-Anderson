import Critical.ShortAnchorMove

/-! Simultaneous stationarity of every centered endpoint pairing and of
the connected fourth cumulant. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


abbrev Four := (Ends × Ends) × (Ends × Ends)
abbrev fourthLaw : Measure Four := (endpointLaw.prod endpointLaw).prod (endpointLaw.prod endpointLaw)
def along₂ (x : UnitTorus) (p : Ends × Ends) := (along x p.1,along x p.2)
def along₃ (x : UnitTorus) (p : Triple Ends) := (along₂ x p.1,along x p.2)
def along₄ (x : UnitTorus) (p : Four) := (along₂ x p.1,along₂ x p.2)

private theorem push {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure X} {ν : Measure Y} {f : X → Y} {G : Y → ℝ}
    (hp : MeasurePreserving f π ν) (hg : Measurable G) :
    (∫ x, G x ∂ν) = ∫ y, G (f y) ∂π := by
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable

private theorem pairIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {π : Measure (X × X)} (hf : MeasurePreserving Prod.fst π μ)
    (hs : MeasurePreserving Prod.snd π μ) {F G : X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ᵐ u ∂π, F u.2 = G u.1) : (∫ u,F u ∂μ) = ∫ u,G u ∂μ :=
  (push hs hF).trans ((integral_congr_ae he).trans (push hf hG).symm)

private theorem section_meas {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {F : X → E → ℝ} (h : Measurable (Function.uncurry F)) (p : E) :
    Measurable (fun x => F x p) :=
  h.comp (measurable_id.prodMk (measurable_const (a := p)))

private theorem centered_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {d : Random X} (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖d.V ω‖ ≤ C)
    (x : UnitTorus) {π : Measure (X × X)} (hf : MeasurePreserving Prod.fst π μ)
    (hs : MeasurePreserving Prod.snd π μ)
    (hh : ∀ᵐ u ∂π, ∀ p : Ends, field hw (d.V u.2) (along x p) = field hw (d.V u.1) p) :
    ∀ᵐ u ∂π, ∀ p : Ends, (physicalDensity hw μ d hd).w u.2 (along x p) =
      (physicalDensity hw μ d hd).w u.1 p := by
  have hm (p : Ends) : Measurable (fun ω => field hw (d.V ω) p) :=
    section_meas (field_meas hw d) p
  apply hh.mono
  intro u hu p
  have he : averageField hw μ d (along x p) = averageField hw μ d p :=
    pairIntegral hf hs (hm (along x p)) (hm p) (hh.mono fun _ hw => hw p)
  change field hw (d.V u.2) (along x p) - averageField hw μ d (along x p) =
    field hw (d.V u.1) p - averageField hw μ d p
  rw [he,hu p]

private theorem propagate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : Density μ endpointLaw) (x : UnitTorus) {π : Measure (X × X)}
    (hf : MeasurePreserving Prod.fst π μ) (hs : MeasurePreserving Prod.snd π μ)
    (hh : ∀ᵐ u ∂π, ∀ p : Ends, r.w u.2 (along x p) = r.w u.1 p) :
    (∀ p, r.moment₃ (along₃ x p) = r.moment₃ p) ∧
      ∀ p, r.connected (along₄ x p) = r.connected p := by
  have hm (p) : Measurable (fun ω => r.w ω p) :=
    r.measurable.comp (measurable_id.prodMk (measurable_const (a := p)))
  have he (p : Ends × Ends) :
      Measurable (fun ω => r.two ω p) := (hm p.1).mul (hm p.2)
  have ht (p : Triple Ends) :
      Measurable (fun ω => r.three ω p) := (he p.1).mul (hm p.2)
  have hv (p : Four) :
      Measurable (fun ω => r.four ω p) := (he p.1).mul (he p.2)
  have h₂ (p q : Ends) : r.moment₂ (along x p,along x q) = r.moment₂ (p,q) := by
    exact pairIntegral hf hs (he (along x p,along x q)) (he (p,q)) (hh.mono fun _ hu => congrArg₂ (· * ·) (hu p) (hu q))
  have h₄ (p : Four) : r.moment₄ (along₄ x p) = r.moment₄ p := by
    exact pairIntegral hf hs (hv (along₄ x p)) (hv p) (hh.mono fun _ hu => by
      simp only [Density.four,Density.two,along₄,along₂,hu])
  constructor
  · intro p
    exact pairIntegral hf hs (ht (along₃ x p)) (ht p) (hh.mono fun _ hu => by
      simp only [Density.three,Density.two,along₃,along₂,hu])
  intro p
  rw [Density.connected,Density.connected,h₄]
  simp only [slotProd,Density.direct,Density.exchanged,along₄,along₂,h₂]

theorem shift_moments (h : ShiftLayers b) (x : UnitTorus) :
    (∀ p, (r₀).moment₃ (along₃ x p) = (r₀).moment₃ p) ∧
      ∀ p, (r₀).connected (along₄ x p) = (r₀).connected p := by
  obtain ⟨π,hf,hs,hh⟩ := y.field_coupling hw h₁ z h x
  exact propagate (r₀) x hf hs (centered_pair hw (y.V_bound hw h₁ z) x hf hs hh)

end Critical.ShortTest.ShortAt
