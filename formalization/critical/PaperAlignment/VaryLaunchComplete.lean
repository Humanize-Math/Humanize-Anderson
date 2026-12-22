import PaperAlignment.VaryLaunchReturn
import PaperAlignment.VaryLaunchStages
import Critical.GridClosure
import FixedMass.Talenti

/-! No matrix-specific statistical or analytic premise is required
for the initial dyadic passage, for any realization of the noise. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory.Chart Shooting
open Shield.Method.Vary.MatrixStart Shield.Alarm.Selection
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 875000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {x : ℕ → Frame} {u : ℝ}

theorem point_noise {Ξ : Type*} [MeasurableSpace Ξ] {Q : ProbabilityMeasure Ξ}
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ))
    {N L : ℝ} (t : Record.Point N L) :
    t.law φ W = t.law φ V := by
  apply ProbabilityMeasure.toMeasure_injective
  let F := fun x => kernel16 (t.directInverse x)
  have he := φ.law_sample_eq_of_whiteNoiseLaw W V t.i.positive
  have hm : Measurable F := kernel16_continuous.measurable.comp t.directInverse_measurable
  have h := congrArg (Measure.map F) he
  rw [Measure.map_map hm (φ.measurable_sample _ _), Measure.map_map hm (φ.measurable_sample _ _)] at h
  rw [← t.original_law φ W,← t.original_law φ V]
  exact h

theorem first_dyadic
    (hw : Window atTop u (fun n => (x n).i) (fun n => (x n).G)) :
    ∃ α : ℝ, 0 < α ∧ FirstReturn φ W x α := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨α,_,hr⟩ := motion_complete φ V hT
  obtain ⟨β,p,hp⟩ := hr.exists
  have h := hp.opening_inputs hT hw
  obtain ⟨s,m,B,J,A,b,r,hl,he,hc⟩ := h.stages hw p.tiny le_rfl hT
  have h₀ := first_return_of_stages hw p.rate p.upper hl he hc
  refine ⟨α,p.rate,?_⟩
  unfold FirstReturn
  simp_rw [Frame.law_eq_of_whiteNoiseLaw φ W V,point_noise φ W V]
  exact h₀

end Critical.VaryEndpoint
