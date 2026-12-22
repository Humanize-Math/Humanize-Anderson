import Critical.AnnulusEvenBound
import Critical.TangentFlowSpaceNumbers

/-! Taking a fourth moment after discarding the local activation event. -/
noncomputable section
namespace Critical.Tangent.Cubic.Warm
open MeasureTheory Filter Topology Even
set_option maxHeartbeats 560000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem rare_four {F : Z → ℂ} {E : Set Z} {a D : ℝ} (hE : MeasurableSet E) (hm : Measurable F)
    (hf : ∀ z, ‖F z‖ ≤ D ∧ (z ∉ E → ‖F z‖ ≤ D*a))
    {L : ℝ} (hl : 0 ≤ L) (hb : D^4*(μ.real E+a^4) ≤ L^4) :
    Bound μ 4 F L := by
  let G := fun z => E.indicator (fun _ => D^4) z + (D*a)^4
  have hG : Integrable G μ :=
    ((integrable_const _).indicator hE).add (integrable_const _)
  have he (z) : ‖F z‖^4 ≤ G z := by
    by_cases hz : z ∈ E
    · dsimp [G]
      rw [Set.indicator_of_mem hz]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hf z).1 4).trans
        (le_add_of_nonneg_right (by positivity))
    · dsimp [G]
      rw [Set.indicator_of_not_mem hz,zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hf z).2 hz) _
  have hi : Integrable (fun z => ‖F z‖^4) μ :=
    hG.mono' (hm.norm.pow_const _).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖F z‖^4)]
      exact he z)
  refine Bound.of_moment (by decide) hl hm.aestronglyMeasurable hi
    ((integral_mono hi hG he).trans ?_)
  dsimp [G]
  rw [integral_add ((integrable_const _).indicator hE) (integrable_const _),
    integral_indicator_const _ hE,smul_eq_mul,integral_const,show μ.real Set.univ = 1 by simp,one_smul]
  exact le_trans (le_of_eq (by ring)) hb

theorem rare_scaled {F : Z → ℂ} {E : Set Z} {s a C : ℝ} (hs : 0 < s) (hE : MeasurableSet E) (hm : Measurable F)
    (hf : ∀ z, s^3*‖F z‖ ≤ C ∧ (z ∉ E → s^3*‖F z‖ ≤ C*a))
    {L : ℝ} (hl : 0 ≤ L) (hb : C^4*(μ.real E+a^4) ≤ (L/2)^4) :
    Bound μ 4 F (L/s^3/2) := by
  refine rare_four (a:=a) (D:=C/s^3) hE hm ?_ (by positivity) ?_
  · intro z
    constructor
    · exact (le_div_iff₀' (by positivity)).mpr (hf z).1
    intro hz
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' (by positivity)).mpr ((hf z).2 hz)
  · rw [div_pow,div_mul_eq_mul_div,div_right_comm L,div_pow]
    exact div_le_div_of_nonneg_right hb (by positivity)

end Critical.Tangent.Cubic.Warm

