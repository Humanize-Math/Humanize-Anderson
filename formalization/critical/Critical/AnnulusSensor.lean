import Critical.AnnulusCharts

noncomputable section
namespace Critical.Tangent
open Topology Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ω → E} {d : Ω → E →L[ℝ] ℝ}

/-- A reading on the represented potentials. Smoothness is only needed
near a represented point, even when the inverse formula for the reading is
undefined elsewhere. -/
structure Sensor (v : Ω → E) (B : Ω → ℝ) (d : Ω → E →L[ℝ] ℝ) where
  read : E → ℝ
  actual : ∀ z, read (v z) = B z
  smooth : ∀ z, ContDiffAt ℝ 1 read (v z)
  derivative : ∀ z, HasFDerivAt read (d z) (v z)
  bound : ∃ M : ℝ, ∀ z, ‖B z‖ ≤ M
  lip : ∃ K : ℝ≥0, LipschitzOnWith K read (range v)

namespace Sensor
variable (c : Sensor v B d)

omit [MeasurableSpace Ω] in
theorem representative : ∃ (K : ℝ≥0) (f : E → ℝ), LipschitzWith K f ∧ EqOn c.read f (range v) := by
  obtain ⟨K,hK⟩ := c.lip
  exact ⟨K,hK.extend_real⟩

omit [MeasurableSpace Ω] in
theorem along {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    (he : EqOn c.read f (range v)) {x : ℝ → E} {z : ℝ → Ω}
    (hx : Continuous x) (hv : ∀ᵐ t : ℝ, x t = v (z t)) {t : ℝ} {a : E}
    (ht : x t = v (z t)) (ha : HasDerivAt x a t) :
    HasDerivAt (fun t => f (x t)) (d (z t) a) t := by
  have hd : HasFDerivAt c.read (d (z t)) (x t) := ht.symm ▸ c.derivative _
  have hs : ContDiffAt ℝ 1 c.read (x t) := ht.symm ▸ c.smooth _
  have heq : (fun t => f (x t)) =ᵐ[volume] c.read ∘ x :=
    hv.mono fun u hu => (he (show x u ∈ range v from ⟨z u,hu.symm⟩)).symm
  have h₀ : ∀ᶠ u in 𝓝 t, ContinuousAt (c.read ∘ x) u :=
    ((hx.tendsto t).eventually (hs.eventually (by simp))).mono fun u hu =>
      hu.continuousAt.comp (hx.continuousAt)
  obtain ⟨U,hU,ho,ht'⟩ := mem_nhds_iff.mp h₀
  have hq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae heq) ho
    (hf.continuous.comp hx).continuousOn (fun u hu => (hU hu).continuousWithinAt)
  exact (hd.comp_hasDerivAt t ha).congr_of_eventuallyEq
    ((ho.eventually_mem ht').mono fun _ hu => hq hu)

end Sensor
end Critical.Tangent
