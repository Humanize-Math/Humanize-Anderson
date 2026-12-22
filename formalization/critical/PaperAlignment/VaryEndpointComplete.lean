import PaperAlignment.VaryEndpointGrid
import Critical.GridClosure
import FixedMass.Talenti

/-! Full multiscale selection with a moving physical kinetic matrix.
All constants, including those in the angular and mass readings, may
be fixed before taking the limit along the supplied matrix window. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance matrixSelectionCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]


variable {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame}



open MatrixStart
variable {u}

theorem matrix_motion_complete
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ MatrixInputs φ W u d l x := by
  obtain ⟨a,b,hr⟩ := motion_complete φ W FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨hp,he⟩
  exact ⟨a,hp.readout,rfl,le_refl 63,le_rfl,hp.upper,
    he.matrix_inputs FixedMass.talenti_sharp_sobolev_four hw⟩

theorem matrix_selection_complete
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
    ∃ᶠ R in atTop, ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧
    ∃ᶠ J in atTop, ∃ A : ℝ, ∀ K₀ : ℝ, ∃ a : Rules, K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ β/60 ∧
      ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k,
        let q := p.plan A
        p.Control J A (|u|+1) a ∧ q.Ready ∧
        (∀ j ≤ q.k, p.Stem J A a j q.base) ∧
        (∀ j < q.k, Interior (p.obs j q.base) P b.B (q.F (j+1) q.base)) := by
  obtain ⟨_,_,h⟩ := matrix_motion_complete φ W hw
  refine h.mono ?_
  rintro β ⟨_,d,rfl,_,_,_,_,_,hB⟩
  refine hB.mono ?_
  rintro B ⟨s,m,_,_,_,_,_,_,ht⟩
  obtain ⟨t,hR⟩ := ht.exists
  refine ⟨s,m,hR.mono ?_⟩
  rintro R ⟨b,hb,hR,_,_,hJ⟩
  refine ⟨b,hb,hR,hJ.mono ?_⟩
  intro J h
  let A := (rateAt t).height φ d.s.β J
  refine ⟨A,fun K₀ => ?_⟩
  obtain ⟨a,hk,hd,hc,_,_,_,_,h⟩ := h K₀
  refine ⟨observe W φ m B J b.B a,hk,hd,hc,?_⟩
  filter_upwards [h] with k hk
  filter_upwards [hk] with n hn
  obtain ⟨p,hp⟩ := hn
  have hh := hp.ready.1
  refine ⟨p,hp,hp.ready,?_,fun _ hj => hp.selected hj⟩
  intro j hj
  exact hp.stem hj hh.1 (fun i hi => hh.2 i (hi.trans hj))

end Critical.Trajectory.Chart
