import Critical.RadialSweep

/-! Continuity of a smoothed decision in the uniform norm. The
auxiliary noise stays fixed as the physical mass varies. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

namespace VaryMass
variable {Z : Type} [MeasurableSpace Z] {w : ℝ}

theorem mask_cont {D : Set ℝ} (b : ℝ → Choice Z) (d : Density) (hw : 0 < w)
    (η : Z → C(UnitTorus, ℝ)) (u : Z) (hc : ∀ y, ContinuousOn (fun x => (b x).F u y) D) :
    ContinuousOn (fun x => (b x).mask d hw η u) D := by
  have hh : Continuous (fun z : D × UnitTorus => (b z.1).smooth d hw u z.2) := by
    apply continuous_of_dominated (bound := fun _ => ‖d.kernel hw‖)
    · intro z
      have hf : Measurable ((b z.1).F u) := (b z.1).measurable.comp measurable_prodMk_left
      exact (((d.continuous hw).measurable.comp measurable_prodMk_left).mul hf).aestronglyMeasurable
    · intro z
      refine ae_of_all _ fun y => ?_
      have h := (b z.1).range u y
      rw [norm_mul,Real.norm_of_nonneg h.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) h.2).trans
        ((d.kernel hw).norm_coe_le_norm (z.2-y))
    · exact integrable_const _
    · refine ae_of_all _ fun y => ?_
      have hf : Continuous (fun x : D => (b x).F u y) :=
        continuousOn_iff_continuous_restrict.mp (hc y)
      exact ((d.continuous hw).comp (continuous_snd.prodMk continuous_const)).mul
        (hf.comp continuous_fst)
  rw [continuousOn_iff_continuous_restrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ψ_smooth.continuous.comp
    (hh.add (j₀_smooth.continuous.comp ((η u).continuous.comp continuous_snd)))

theorem multiplication_cont : Continuous Screen.multiplication := by
  let c : C(ℝ,ℂ) := ⟨Complex.ofReal,Complex.continuous_ofReal⟩
  have hc : Continuous (fun m : C(UnitTorus, ℝ) => c.comp m) := ContinuousMap.continuous_postcomp c
  exact torusMultiplicationCLM.continuous.comp hc

end VaryMass
end Critical.Shield
