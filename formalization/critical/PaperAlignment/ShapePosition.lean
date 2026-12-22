import PaperAlignment.ShapeCrossOutput
import PaperAlignment.ShapeSeparation

/-! Identification of a moving mass by its limiting law for the standard cutoff. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u m : ℝ} {x : ℕ → Frame} {c : ℕ → ℝ}


variable {i : ℕ → Cutoff} {ν : Law}


theorem mass_position (hi : Tendsto i atTop (Cutoff.approach u))
    (ht : Tendsto (fun n => physicalLaw φ W (i n) (c n)) atTop (𝓝 (laws φ W u m))) :
    Tendsto (fun n => (c n-referenceMass φ W (i n))/(i n).width) atTop (𝓝 m) := by
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have hp := family_positive (family φ W u) m
  let a := fun n => (c (σ n) - referenceMass φ W (i (σ n))) / (i (σ n)).width
  have hn : ¬Tendsto (fun n => |a n|) atTop atTop := by
    intro hd
    exact hp.ne (tendsto_nhds_unique
      (family_escape (i := i ∘ σ) (c := c ∘ σ) (family φ W u) (hi.comp hσ) hd)
      ((score_cont.tendsto _).comp (ht.comp hσ)))
  rw [tendsto_atTop,not_forall] at hn
  obtain ⟨R,hR⟩ := hn
  have hf : ∃ᶠ n in atTop, a n ∈ Set.Icc (-R) R := by
    exact (show ∃ᶠ n in atTop, ¬ R ≤ |a n| from by
      simpa only [Filter.Frequently,not_not] using hR).mono fun n h => abs_le.mp (le_of_not_ge h)
  obtain ⟨t,_,τ,hτ,ha⟩ := isCompact_Icc.tendsto_subseq' hf
  have he : laws φ W u t = laws φ W u m := tendsto_nhds_unique
    (family_moving (i := i ∘ σ ∘ τ) (c := c ∘ σ ∘ τ) (family φ W u)
      (hi.comp (hσ.comp hτ.tendsto_atTop)) ha)
    (ht.comp (hσ.comp hτ.tendsto_atTop))
  have he' : criticalLaw φ W (u+correction φ) t = criticalLaw φ W (u+correction φ) m := by
    simpa only [criticalLaw,corrected,add_sub_cancel_right] using he
  rw [← ((fixed_joint _ _ _ _).1.mp he').2]
  exact ⟨τ,ha⟩

theorem fixed_origin {b : ℕ → ℝ} {a s t : ℝ} (hi : Tendsto i atTop (Cutoff.approach u))
    (hs : Tendsto (fun n => physicalLaw φ W (i n) (b n + (i n).width*s))
      atTop (𝓝 (laws φ W u m)))
    (ht : Tendsto (fun n => physicalLaw φ W (i n) (b n + (i n).width*t))
      atTop (𝓝 (laws φ W u a))) : t-s = a-m := by
  have he := (mass_position (c := fun n => b n + (i n).width*t) hi ht).sub
    (mass_position (c := fun n => b n + (i n).width*s) hi hs)
  refine tendsto_nhds_unique tendsto_const_nhds (he.congr' ?_)
  filter_upwards with n
  rw [← sub_div,show b n + (i n).width*t - referenceMass φ W (i n) -
    (b n + (i n).width*s - referenceMass φ W (i n)) = (i n).width * (t-s) by ring]
  exact mul_div_cancel_left₀ _ (i n).width_pos.ne'

end Critical.Shape
