import PaperAlignment.ShapeClusterMatch
import PaperAlignment.VaryCrossChoose
import PaperAlignment.VaryEndpointScore

/-! No centering of the moving sequence is required to establish
membership in the canonical family. -/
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

theorem canonical_mass (hi : Tendsto i atTop (Cutoff.approach u))
    (ht : Tendsto (fun n => physicalLaw φ W (i n) (c n)) atTop (𝓝 ν)) (hp : 0 < score ν) :
    ∃ t, ν = laws φ W u t := by
  let a := fun n => (c n - referenceMass φ W (i n)) / (i n).width
  have hn : ¬Tendsto (fun n => |a n|) atTop atTop := by
    intro hd
    exact hp.ne (tendsto_nhds_unique (family_escape (c := c) (family φ W u) hi hd)
      ((score_cont.tendsto _).comp ht))
  rw [tendsto_atTop,not_forall] at hn
  obtain ⟨R,hR⟩ := hn
  have hf : ∃ᶠ n in atTop, a n ∈ Set.Icc (-R) R := by
    exact (show ∃ᶠ n in atTop, ¬ R ≤ |a n| from by
      simpa only [Filter.Frequently,not_not] using hR).mono fun n h => abs_le.mp (le_of_not_ge h)
  obtain ⟨t,_,τ,hτ,ha⟩ := isCompact_Icc.tendsto_subseq' hf
  exact ⟨t,tendsto_nhds_unique (ht.comp hτ.tendsto_atTop)
    (family_moving (i := i ∘ τ) (c := c ∘ τ) (family φ W u) (hi.comp hτ.tendsto_atTop) ha)⟩

open Trajectory

theorem cross_output {q : Chart} (hi : Tendsto i atTop (Cutoff.approach u))
    (hp : 0 < score ν)
    (hs : ∃ (s : ℝ) (ι : ℕ → ℕ), StrictMono ι ∧
      Tendsto (fun n => (scheme (q.model φ W) φ W u).displaced (i (ι n)) s) atTop
        (𝓝 (lawHomeo.symm ν))) :
    ∃ t, ν = laws φ W u t := by
  obtain ⟨s,ι,hι,ht⟩ := hs
  refine canonical_mass (c := fun n => (q.plan (i (ι n))).base + (i (ι n)).width*s)
    (hi.comp hι.tendsto_atTop) ?_ hp
  change Tendsto (fun n => lawHomeo.symm (physicalLaw φ W (i (ι n))
    ((q.plan (i (ι n))).base + (i (ι n)).width*s))) atTop (𝓝 (lawHomeo.symm ν)) at ht
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using
    (lawHomeo.continuous.tendsto _).comp ht

end Critical.Shape
