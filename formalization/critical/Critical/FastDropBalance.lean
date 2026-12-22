import Critical.FastDropPair
import Critical.FastWaveVariance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropBalanceSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropBalanceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open ProbabilityTheory
namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r J E : ℝ}

structure Scatter (μ : Measure Ω) (X : Ω → ℝ) (A B : ℝ) : Prop where
  measurable : Measurable X
  bound : ∀ z, |X z| ≤ A
  square : ∃ c : ℝ, (∫ z, (X z-c)^2 ∂μ) ≤ B^2

theorem Scatter.mem (h : Scatter μ X A B) : MemLp X 2 μ :=
  MemLp.of_bound h.measurable.aestronglyMeasurable A
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h.bound z)

theorem Scatter.variance (h : Scatter μ X A B) : ProbabilityTheory.variance X μ ≤ B^2 := by
  obtain ⟨c,hc⟩ := h.square
  exact (variance_from_square h.mem c).trans hc

theorem variance_lim {Y : ℝ → Ω → ℝ} (hx : MemLp X 2 μ)
    (hy : ∀ᶠ u in 𝓝[≠] r, Scatter μ (Y u) A B)
    (h : ∀ᵐ z ∂μ, Tendsto (fun u => Y u z) (𝓝[≠] r) (𝓝 (X z))) :
    variance X μ ≤ B^2 := by
  have h₁ : Tendsto (fun u => ∫ z, Y u z ∂μ) (𝓝[≠] r) (𝓝 (∫ z, X z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A)
      (hy.mono (fun _ hu => hu.measurable.aestronglyMeasurable)) ?_ (integrable_const _) h
    filter_upwards [hy] with u hu
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu.bound z
  have h₂ : Tendsto (fun u => ∫ z, (Y u z)^2 ∂μ) (𝓝[≠] r)
      (𝓝 (∫ z, (X z)^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A^2)
      (hy.mono (fun _ hu => (hu.measurable.pow_const 2).aestronglyMeasurable)) ?_
      (integrable_const _) (h.mono fun _ hz => hz.pow 2)
    filter_upwards [hy] with u hu
    exact Eventually.of_forall fun z => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu.bound z) _
  rw [variance_def' hx]
  apply le_of_tendsto (h₂.sub (h₁.pow 2))
  filter_upwards [hy] with u hu
  have hv := hu.variance
  rw [variance_def' hu.mem] at hv
  exact hv

/-- A secant of the insertion alone, with all four exterior vectors
frozen at the base point of the physical path. -/
def secantFee (b f : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (P Q : Ω → Op) (σ u : ℝ) (z : Ω) :=
  let U := correction b f z
  let e := torusOperatorMode 1 0
  let R := reaction (b r) t a z
  let S := reaction (f r) t a z
  show ℝ from -((refSum t a 0)^2*(
    quadratic (U r) (motion (f r) t a L Q σ z e) (R e) +
    quadratic (U r) (S e) (motion (b r) t a L P σ z e) +
    σ⁻¹ * slope (fun v => quadratic (U v) (S e) (R e)) r u))

theorem Arc.price_limit (h : Arc b f r s t a J M H)
    (hq : Mark Q) (L : Coordinates.Kinetic) (σ : ℝ)
    (hp : HasDerivAt (fun u => reaction (b u) s a z) (P z) r)
    (hu : HasDerivAt (fun u => reaction (f u) t a z) (Q z) r) :
    Tendsto (fun u => secantFee b f r t a L (changeScreen (b r) s t a P) Q σ u z)
      (𝓝[≠] r) (𝓝 (observed (f r) t a L Q σ z -
        observed (b r) t a L (changeScreen (b r) s t a P) σ z)) := by
  rw [(h.project hq L σ hp hu).2]
  let e := torusOperatorMode 1 0
  let R (u : ℝ) := reaction (b u) t a z
  let S (u : ℝ) := reaction (f u) t a z
  let U := correction b f z
  have he : ∀ᶠ u in 𝓝 r, R u - S u = S u * U u * R u := by
    filter_upwards [h.stop,h.after,h.principal] with u hb hf ha
    exact difference hb hf ha z
  have hh : DifferentiableAt ℝ (fun v => quadratic (U v) (S r e) (R r e)) r := by
    apply (entry_deriv e (frozen he (h.continuous z) (transfer h.start h.stop hp) hu)).differentiableAt.congr_of_eventuallyEq
    filter_upwards with u
    rw [entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,quadratic,
      h.after.self_of_nhds.symmetric z]
  unfold secantFee pairMark lossMark motion
  exact (((((hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt).const_mul σ⁻¹).const_add _).const_mul _).neg)

end Drop
end Critical.LinearFlow.Meter

