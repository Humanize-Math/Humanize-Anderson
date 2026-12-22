import Critical.TangentFlowSpacePairPath

/-! Simultaneous local Gaussian calculus on the two sides of an insertion. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set PAM4D TopologicalSpace FixedMass
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 420000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N B : Ω → ℝ} {h : H} {V : Ω → H} {D : Ω → H →L[ℝ] ℝ}
local notation "γ" => gaussianReal 0 1

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Ω → E} {w : Ω → F}
    {L : Ω → H →L[ℝ] E} {M : Ω → H →L[ℝ] F} {s : Region μ Y N V}

def StationaryDerivative (μ : Measure Ω) (v R : Ω → E) : Prop :=
  ∀ {G : Ω → ℝ} {D : Ω → E →L[ℝ] ℝ} {K : ℝ},
    Sensor v G D → (∀ z, ‖D z‖ ≤ K) →
    Integrable (fun z => D z (R z)) μ ∧ (∫ z, D z (R z) ∂μ) = 0

variable {Γ I : Type} [MeasurableSpace Γ]
    {ρ : Measure Γ} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    {K : ℝ} {b : Motion Ω Γ I H}

namespace Motion.Charts
structure Evolution (d : b.Charts μ ρ) (v : Ω → E) (L : Ω → H →L[ℝ] E) (K : ℝ) : Prop where
  measured : StronglyMeasurable v
  derivative : AEStronglyMeasurable L μ
  crude : ∀ᵐ z ∂μ, ‖L z‖ ≤ K
  paths : ∀ᵐ t ∂ρ, ∀ p, ∀ hp : p ∈ b.active t,
    Nonempty ((d.cell t p hp).Moves v L (b.h t p.2)) ∧
      ∀ᵐ x ∂γ, Nonempty ((d.cell t p hp).Flow v L x)

namespace Evolution
variable {d : b.Charts μ ρ}
variable (e : d.Evolution v L K)
include e

omit [IsFiniteMeasure μ] [IsFiniteMeasure ρ] in
theorem join (g : d.Evolution w M K) :
    d.Evolution (fun z => (v z,w z)) (fun z => (L z).prod (M z)) K := by
  refine ⟨e.measured.prodMk g.measured,?_,?_,?_⟩
  · have hc : Continuous (fun p : (H →L[ℝ] E) × (H →L[ℝ] F) => p.1.prod p.2) :=
      by
        have h₀ : Continuous (fun p : (H →L[ℝ] E) × (H →L[ℝ] F) =>
            (ContinuousLinearMap.inl ℝ E F).comp p.1 + (ContinuousLinearMap.inr ℝ E F).comp p.2) :=
          (continuous_const.clm_comp continuous_fst).add (continuous_const.clm_comp continuous_snd)
        refine h₀.congr ?_
        intro p
        ext1 u
        simp
    exact hc.comp_aestronglyMeasurable (e.derivative.prodMk g.derivative)
  · filter_upwards [e.crude,g.crude] with z hz hw
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hz) ?_
    intro u
    exact max_le ((L z).le_of_opNorm_le hz _) ((M z).le_of_opNorm_le hw _)
  filter_upwards [e.paths,g.paths] with t ht hu
  intro p hp
  obtain ⟨⟨a⟩,ha⟩ := ht p hp
  obtain ⟨⟨b⟩,hb⟩ := hu p hp
  refine ⟨⟨a.join b⟩,?_⟩
  filter_upwards [ha,hb] with x hx hy
  exact ⟨hx.some.join hy.some⟩

theorem stationary [CompleteSpace H] : StationaryDerivative μ v (fun z => L z (b.average ρ z)) := by
  intro G D C h hD
  have hh := h.functional e.measured e.derivative hD e.crude
  refine b.admissible (d.usable hh ?_)
  filter_upwards [e.paths] with t ht
  intro p hp
  obtain ⟨⟨l⟩,hr⟩ := ht p hp
  exact ⟨l.shift h,Region.rotate_of_flow h e.measured hD hr⟩

end Evolution
end Motion.Charts
end Critical.Tangent
