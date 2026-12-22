import Critical.TangentFlowTrace


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {A B D : Ω → ℝ} {X Y Z : Random Ω} {U V : ℝ → Random Ω}
  {F G : I → Random Ω} {K L : ℝ}

/-- A fixed majorant for the single marked row. Products with ordinary
rows preserve this majorant, which only needs an integrable first moment. -/
structure Guarded (A : Ω → ℝ) (X : Random Ω) : Prop where
  positive : ∀ z, 0 ≤ A z
  measured : Measurable X
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖X z‖ ≤ K*A z

theorem Guarded.add (h : Guarded A X) (k : Guarded A Y) : Guarded A (X+Y) := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  obtain ⟨D,hd,h₂⟩ := k.bound
  refine ⟨h.positive,h.measured.add k.measured,C+D,add_nonneg hc hd,fun z => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ z) (h₂ z))

theorem Guarded.mul (h : Guarded A X) (k : Guarded B Y) : Guarded (A*B) (X*Y) := by
  obtain ⟨C,hc,h₁⟩ := h.bound
  obtain ⟨D,hd,h₂⟩ := k.bound
  refine ⟨fun z => mul_nonneg (h.positive z) (k.positive z),h.measured.mul k.measured,
    C*D,mul_nonneg hc hd,fun z => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,mul_mul_mul_comm C D]
  exact mul_le_mul (h₁ z) (h₂ z) (norm_nonneg _) (mul_nonneg hc (h.positive z))

theorem Guarded.integrable (h : Guarded A X) (hi : Integrable A μ) : Integrable X μ := by
  obtain ⟨C,_,hb⟩ := h.bound
  exact (hi.const_mul C).mono' h.measured.aestronglyMeasurable (.of_forall hb)

def speed (U : ℝ → Random Ω) (t : ℝ) (z : Ω) := deriv (fun s => U s z) t

structure Curve (a : RealAxis.HeatSymbol) (t : ℝ) (A : Ω → ℝ) (U : ℝ → Random Ω)
    (F : I → Random Ω) : Prop where
  value : Guarded A (U t)
  slope : Guarded A (speed U t)
  around : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝 t, Measurable (U u) ∧ ∀ z,
    DifferentiableAt ℝ (fun s => U s z) u ∧ ‖U u z‖ ≤ K*A z ∧ ‖speed U u z‖ ≤ K*A z
  piece : ∀ k, Guarded A (F k)
  series : ∀ z, HasSum (fun k => coeff a t k * F k z) (speed U t z)
  costs : ∃ p : I → ℝ, Summable p ∧ (∀ k, 0 ≤ p k) ∧
    ∀ k z, ‖coeff a t k * F k z‖ ≤ p k * A z

theorem Curve.deriv (h : Curve a t A U F) (z : Ω) :
    HasDerivAt (fun u => U u z) (speed U t z) t := by
  obtain ⟨_,_,hh⟩ := h.around
  exact (hh.self_of_nhds.2 z).1.hasDerivAt

theorem Curve.mean (h : Curve a t A U F) (hi : Integrable A μ) :
    Trace a t (fun u => avg μ (U u)) (fun k => avg μ (F k)) := by
  obtain ⟨K,_,hv⟩ := h.around
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp hv
  have hh : HasDerivAt (fun u => ∫ z, U u z ∂μ) (∫ z, speed U t z ∂μ) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=U) (F':=speed U) hε
      (hv.mono (fun _ hx => hx.1.aestronglyMeasurable)) (h.value.integrable hi)
      h.slope.measured.aestronglyMeasurable
      (.of_forall fun z u hu => ((he u hu).2 z).2.2)
      (hi.const_mul K) (.of_forall fun z u hu => ((he u hu).2 z).1.hasDerivAt)).2
  unfold avg
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.deriv]
  obtain ⟨p,hp,_,hc⟩ := h.costs
  have hs : HasSum (fun k => ∫ z, coeff a t k*F k z ∂μ) (∫ z, speed U t z ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F:=fun k z => coeff a t k * F k z)
      (fun k z => p k*A z)
      (fun k => (measurable_const.mul (h.piece k).measured).aestronglyMeasurable)
      (fun k => .of_forall (hc k)) (.of_forall fun z => hp.mul_right _) ?_ (.of_forall h.series)
    simp_rw [tsum_mul_right]
    exact hi.const_mul _
  simpa only [integral_const_mul] using hs

end Critical.Tangent.Cubic
