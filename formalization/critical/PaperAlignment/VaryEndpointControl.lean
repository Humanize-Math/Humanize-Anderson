import PaperAlignment.VaryEndpointGrid
import PaperAlignment.VaryEndpointShadow

/-! Compact approximation for the terminal inverse in the entire
retained interval. The rate and dyadic family do not depend on the
upper cutoff, or on the chosen mass inside the surviving interval. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance matrixApproximationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection




variable {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame}



open MatrixStart
variable {u}



def NearDyadic (k : ℕ) (D r : ℝ) (f : VaryEndpoint.Frame) (z : ℝ) : Prop :=
  ∀ j, k ≤ j → j < f.i.last →
    ∃ w ∈ Set.range (coarse φ W j), dist (lawHomeo.symm (f.law φ W z)) w ≤
      D*Real.exp (-r*scale j)

variable {φ W d}
theorem MatrixInputs.approximate
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (h : MatrixInputs φ W u d l x) (hα : 0 < α) (hα' : 20*α ≤ 1) :
    ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    ∃ᶠ R in atTop, ∃ b : MassBox φ, b.clip = B ∧ b.B = R ∧
    ∃ᶠ J in atTop, ∃ A D : ℝ, 0 < D ∧ ∃ a : Rules,
      ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k,
        let q := p.plan A
        p.Control J A (|u|+1) a ∧ q.Ready ∧
        ∀ z, q.Safe z → NearDyadic φ W k D α (x n) z := by
  obtain ⟨_,_,hB⟩ := h
  refine hB.mono ?_
  rintro B ⟨s,m,_,_,_,_,_,_,ht⟩
  obtain ⟨t,hR⟩ := ht.exists
  refine ⟨s,m,hR.mono ?_⟩
  rintro R ⟨b,hb,hR,_,_,hJ⟩
  refine ⟨b,hb,hR,hJ.mono ?_⟩
  intro J h
  let A := (rateAt t).height φ d.s.β J
  obtain ⟨a,_,_,_,_,_,⟨C,hC,hL⟩,_,h⟩ := h 1
  let v := observe W φ m B J b.B a
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (Walk.shadow_control hα hα' hC hL)
  refine ⟨A,2*(C+33*v.K),by linarith only [v.size,hC],v,?_⟩
  filter_upwards [h,eventually_ge_atTop j₀] with k hk hkj
  filter_upwards [hk,hw.width b] with n hn hi
  obtain ⟨p,hp⟩ := hn
  refine ⟨p,hp,hp.ready,?_⟩
  intro z hz j hj hl
  exact h₀ j (hkj.trans hj) p hp hj hl z hz ((x n).inside (hi z hz.1))

end Critical.Trajectory.Chart
