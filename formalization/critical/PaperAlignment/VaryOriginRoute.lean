import PaperAlignment.ShapePosition
import PaperAlignment.VaryOriginDifference
import PaperAlignment.VaryOriginExtract
import PaperAlignment.VaryCrossRoute

/-! Compact extraction for both masses at one common origin. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Filter Topology Trajectory Trajectory.Chart
open Trajectory.Body
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance varyOriginRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {Z : ℕ → ℕ → Record.Box}
  {α D u : ℝ} {r : Rules} {ν : Law} {q : Chart} {i : ℕ → Cutoff}


variable {c' : ℕ → ℝ} {Z' : ℕ → ℕ → Record.Box} {D' s t : ℝ}

theorem DuoSteps.marks (h : DuoSteps q x c c' Z Z')
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G)) (ha : 0 < α)
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u s)))
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 (Shape.laws φ W u t)))
    (hi : Tendsto i atTop (Cutoff.approach u))
    (hq : q.SinglePath u) (hL : q.L = 2)
    (hc : (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u).Approximation)
    (hz : RouteApprox φ W x c Z α r D) (hz' : RouteApprox φ W x c' Z' α r D')
    (hp : q.CrossPair φ (Seed.copy W 0) i Z) (hp' : q.CrossPair φ (Seed.copy W 0) i Z') :
    Tendsto (fun n => (c' n-c n)/(x n).i.width) atTop (𝓝 (t-s)) := by
  letI := levyProkhorov_complete Fourier
  let V := Seed.copy W 0
  let S := scheme (q.model φ V) φ V u
  have he := (scale_exp_tendsto ha).const_mul (D+1)
  have he' := (scale_exp_tendsto ha).const_mul (D'+1)
  rw [mul_zero] at he he'
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨ρ,a,b,w,hρ,hl,hl',hwj,hw0⟩ :=
    S.two_origins Record.Box.records.coordinates hc hi he he'
      (hz.cross_shadow hL hν u) (hz'.cross_shadow hL hν' u)
      (hp.bounds hq hi (hz.cross_trace hw)) (hp'.bounds hq hi (hz'.cross_trace hw)) hσ
  let ι := i ∘ σ ∘ ρ
  have ht := hσ.comp hρ.tendsto_atTop
  have hf (y z : ℝ) (hy : Tendsto (fun n => S.displaced (ι n) y)
      atTop (𝓝 (lawHomeo.symm (Shape.laws φ W u z)))) :
      Tendsto (fun n => physicalLaw φ V (ι n) ((q.plan (ι n)).base+(ι n).width*y))
        atTop (𝓝 (Shape.laws φ V u z)) := by
    have hh := (lawHomeo.continuous.tendsto _).comp hy
    change Tendsto (fun n => lawHomeo (lawHomeo.symm (physicalLaw φ V (ι n)
      ((q.plan (ι n)).base+(ι n).width*y)))) atTop
      (𝓝 (lawHomeo (lawHomeo.symm (Shape.laws φ W u z)))) at hh
    rw [(Shape.family φ W u).independent (Shape.family φ V u)] at hh
    simpa only [Homeomorph.apply_symm_apply] using hh
  have hid : b-a = t-s := Shape.fixed_origin (i := ι) (b := fun n => (q.plan (ι n)).base)
    (hi.comp ht) (hf a s hl) (hf b t hl')
  rw [← hid]
  exact ⟨ρ,h.difference hw ht hwj hw0⟩

end Critical.Shield.Method.Vary.MatrixStart
