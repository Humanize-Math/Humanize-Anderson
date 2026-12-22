import PaperAlignment.VaryEndpointReset
import Critical.TransitLensActual

/-! Compact finite-dimensional approximants to every fully retained
mass on the same trajectory, uniformly in the initial terminal matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointShadowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}



def coarse (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (z : Record.Box) : Laws :=
  lawHomeo.symm ((z.point j 2 (by norm_num)).law φ W)

theorem coarse_compact (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (j : ℕ) :
    IsCompact (Set.range (coarse φ W j)) := by
  exact isCompact_range (lawHomeo.symm.continuous.comp
    (Record.Box.law_continuous φ W j 2 (by norm_num)))

theorem copied_law {N L : ℝ} (t : Record.Point N L) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    t.law φ (Seed.copy W 0) = t.law φ W := by
  apply ProbabilityMeasure.toMeasure_injective
  let F := fun x => kernel16 (t.directInverse x)
  have he := Seed.copy_law W φ 0 t.i.positive
  have hm : Measurable F := kernel16_continuous.measurable.comp t.directInverse_measurable
  have h := congrArg (Measure.map F) he
  rw [Measure.map_map hm (φ.measurable_sample _ _), Measure.map_map hm (φ.measurable_sample _ _)] at h
  rw [← t.original_law φ W,← t.original_law φ (Seed.copy W 0)]
  exact h

namespace Walk
variable {p : Walk W m B f b k} {z : ℝ} {j : ℕ} {C α : ℝ}

theorem compressed (hl : j < f.i.last) :
    lawHomeo.symm (p.vertex z j) ∈ Set.range (coarse φ W j) := by
  rw [vertex,if_pos hl,Batch.dyadic_index hl,stateLaw,dif_pos (scale_pos j),
    copied_law]
  obtain ⟨y,hy,_⟩ := Record.Box.represent (j := j) (by norm_num : (0:ℝ) ≤ 2)
    (record (scale_pos j) (p.state (f.i.last-j+1) z)) 0 (by norm_num : |(0:ℝ)| ≤ 0)
  exact ⟨y,by rw [coarse,hy]⟩

theorem terminal :
    lawHomeo.symm (p.vertex z f.i.last) = lawHomeo.symm (f.law φ W z) := by
  rw [vertex,if_neg (lt_irrefl _),VaryEndpoint.Frame.law,
    VaryEndpoint.Frame.law,copied_law]

theorem shadow_control (hb : 0 < α) (ha : 20*α ≤ 1) (hc : 0 ≤ C)
    (hl : ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z), LawRays W φ m B J b.B N Z C α r) :
    let D := C + 33*r.K
    ∀ᶠ j in atTop, ∀ {k : ℕ} {f : VaryEndpoint.Frame} (p : Walk W m B f b k)
      {A H : ℝ}, p.Control J A H r → k ≤ j → j < f.i.last →
      ∀ z, (p.plan A).Safe z → Inside f.i.length (f.body z) →
      ∃ w ∈ Set.range (coarse φ W j), dist (lawHomeo.symm (f.law φ W z)) w ≤
        2*D*Real.exp (-α*scale j) := by
  intro D
  have hd : 0 < D := by dsimp [D]; linarith only [hc,r.size]
  have hbound := RealAxis.eventual_resets (φ := φ) (W := Seed.copy W 0) hb ha hd
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (scale_tendsto.eventually
    (hl.and (hbound.and (eventually_ge_atTop (1:ℝ)))))
  filter_upwards [eventually_ge_atTop j₀,Paths.shadow (X := Laws) hd hb] with j hj hh
  intro k f p A H h hk hlast z hz hi
  refine ⟨_,compressed (p := p) (z := z) hlast,?_⟩
  rw [← terminal (p := p)]
  refine hh _ hlast.le (fun n => lawHomeo.symm (p.vertex z n)) ?_
  intro n hn hlast'
  obtain ⟨hR,ht,hs⟩ := h₀ n (hj.trans hn)
  have he : ∀ l ≤ f.i.last-n, p.Stem J A r l z := by
    intro l hl'
    have hlen : l ≤ (p.plan A).k := by
      change l ≤ f.i.last+1-k
      omega
    exact h.stem hlen hz.1 (fun i hi => hz.2 i (hi.trans hlen))
  exact (ht (h.reset (hk.trans hn) hlast' hi he hs hc hR)).mesh.bound

end Walk
end Critical.Shield.Method.Vary.MatrixStart
