import PaperAlignment.ShapeSweepLaw
import PaperAlignment.ShapeSweepEnd
import Critical.StripBody

/-! The state of the finite experiment uses the physical (c,g,G-I)
coordinates of the descent, with a shape coordinate in [0,1]. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepBodyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L : ℝ} (hL : 0 < L)


abbrev Place := ℝ × Body

def domain (L : ℝ) : Set Place := {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z.2.Inside L}

def ofBody {x : Body} (h : x.Inside L) : Frame :=
  ⟨x.cut hL h, x.G, x.symm, x.cube h.matrix, by
    have hc := x.corridor hL h
    simpa only [Body.length x hL h] using hc⟩

def physical (base : Frame) : Experiment Place := by
  classical
  exact ⟨Prod.fst, fun z => if h : z.2.Inside L then ofBody hL h else base, fun z => z.2.1⟩

variable (base : Frame) {z : Place}

theorem frame_eq (hz : z.2.Inside L) : (physical hL base).f z = ofBody hL hz :=
  dif_pos hz

theorem stationary (hz : z.2.Inside L) :
    ((physical hL base).f z).i.length = L := by
  rw [frame_eq hL base hz]
  exact Body.length _ hL hz

theorem physical_law (hz : z.2.Inside L) :
    (physical hL base).law φ ψ W z =
      (z.2.point hL hz).law (mix φ ψ z.1) W := by
  rw [Experiment.law,frame_eq hL base hz]
  rfl

theorem physical_continuous : ContinuousOn ((physical hL base).law φ ψ W) (domain L) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  let v (y : domain L) := y.val.2.point hL y.property.2
  have hc : Tendsto (fun n => (u n).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp hu
  have hg (y : domain L) : (v y).g = y.val.2.2.1 := Body.g _ _ _
  have ht := Record.Point.shape_law_tendsto (v ∘ u) (v x) φ W ψ
    (a := fun n => (u n).val.1) (fun n => (u n).property.1) x.property.1 hc.fst_nhds
    (fun n => rfl) hc.snd_nhds.fst_nhds (by simp_rw [Function.comp_apply,hg]; exact hc.snd_nhds.snd_nhds.fst_nhds)
    (fun i j => ((Body.continuous_G i j).tendsto _).comp hc.snd_nhds)
  simp only [Function.comp_def,Set.restrict_apply]
  rw [physical_law φ ψ W hL base x.property.2]
  exact ht.congr (fun n => (physical_law φ ψ W hL base (u n).property.2).symm)

end Sweep
end Critical.Shape
