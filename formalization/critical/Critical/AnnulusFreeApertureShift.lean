import Critical.AnnulusFreeRaw
import Critical.AnnulusFreeCoordinateShift
import Critical.AnnulusFreeBeams

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace Set Metric
open scoped Classical FixedMass ContinuousMap
local instance whirlApertureShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

set_option maxHeartbeats 550000
open Shield.Alarm.OffBall Cylindrical.Channel

theorem after_conditional {X E G : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (hm : m ≤ mX)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : E →L[ℝ] G) {F : X → E} (hF : Integrable F ν) :
    (L ∘ ν[F|m]) =ᵐ[ν] ν[L ∘ F|m] := by
  have hh : Integrable ν[F|m] ν := integrable_condExp
  let T := ν[F|m]
  have he : StronglyMeasurable[m] T := stronglyMeasurable_condExp
  have h₁ : Integrable (L ∘ F) ν := L.integrable_comp hF
  have h₂ : Integrable (L ∘ T) ν := L.integrable_comp hh
  refine ae_eq_condExp_of_forall_setIntegral_eq (f:=L ∘ F) (g:=L ∘ T) hm h₁
    (fun _ _ _ => h₂.integrableOn) ?_
    ((L.continuous.comp_stronglyMeasurable he).aestronglyMeasurable)
  intro A hA _
  exact (L.integral_comp_comm (μ:=ν.restrict A) hh.integrableOn).trans
    ((congrArg L (setIntegral_condExp hm hF hA)).trans (L.integral_comp_comm (μ:=ν.restrict A) hF.integrableOn).symm)

theorem functional_shift_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E ≃ₗᵢ[ℝ] E) (F G : E →L[ℝ] ℝ) (h : ∀ u, F u = G (J u)) :
    ‖F‖ = ‖G‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => by
      rw [h,← J.norm_map u]
      exact G.le_opNorm _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  obtain ⟨v,rfl⟩ := J.surjective u
  rw [← h,J.norm_map]
  exact F.le_opNorm _

namespace Coupling
variable {x : UnitTorus} {l : ℕ} (π : Coupling W (shiftNoise x))

theorem aperture_shift {R c : ℝ} {a : UnitTorus}
    {F G : (ℕ → Ω) → (Directions l) →L[ℝ] ℝ} {H : Set (ℕ → Ω)}
    (hh : ∀ᵐ z ∂ν₀, z ∈ H) (hF : Integrable F ν₀) (hG : Integrable G ν₀)
    (hf : ∀ᵐ p ∂π.law, ∀ u, F p.1 u = G p.2 (shiftBundle l x u)) :
    ∀ᵐ p ∂π.law, ∀ u, apertureField ν₀ (regions W) H a R c F p.1 u =
      apertureField ν₀ (regions W) H (a+x) R c G p.2 (shiftBundle l x u) := by
  let L : (Directions l →L[ℝ] ℝ) →L[ℝ] (Directions l →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Directions l) (Directions l) ℝ).flip
      (shiftBundle l x).toContinuousLinearEquiv.toContinuousLinearMap
  let U := closedBall a R
  let V := closedBall (a+x) R
  have hu : ∀ y, y-x ∈ U ↔ y ∈ V := fun y => by
    simp only [U,V,mem_closedBall,shifted_distance]
  have he : (F ∘ Prod.fst) =ᵐ[π.law] (L ∘ G) ∘ Prod.snd := by
    filter_upwards [hf] with p hp
    exact ContinuousLinearMap.ext hp
  filter_upwards [π.shifted_cond hu hF (L.integrable_comp hG) he,
    π.right.quasiMeasurePreserving.ae (after_conditional (mX:=inferInstance) (m:=(rawInfo W V).space) (ν:=ν₀) (F:=G) (rawInfo W V).le L hG),
    π.left.quasiMeasurePreserving.ae hh,π.right.quasiMeasurePreserving.ae hh]
    with p hp hq hx hy
  let A := (ν₀)[F|(rawInfo W U).space] p.1
  let B := (ν₀)[G|(rawInfo W V).space] p.2
  have he' : A = L B := hp.trans hq.symm
  have h : ∀ u, A u = B (shiftBundle l x u) := fun u => by rw [he'];rfl
  have hn := functional_shift_norm (shiftBundle l x) A B h
  intro u
  change (if p.1 ∈ H ∧ ‖A‖ ≤ c then A.comp (beams _ a R) else 0) u =
    (if p.2 ∈ H ∧ ‖B‖ ≤ c then B.comp (beams _ (a+x) R) else 0) _
  simp only [hx,hy,true_and,hn]
  split
  · simp only [ContinuousLinearMap.comp_apply,h,translated_beams]
  rfl

end Coupling

end Critical.Tangent.FreeSum
