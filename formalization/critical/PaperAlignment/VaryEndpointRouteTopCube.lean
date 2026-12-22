import PaperAlignment.VaryEndpointRouteVertex

/-! The first dyadic cut has an interior budget at the stop length. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteTopCubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}



namespace Walk
variable {p : Walk W m B f b k} {a : ℝ}

theorem Control.route_inside (h : p.Control J A H r)
    (hn : n < f.i.last+1-k) (hs : p.Stem J A r n a) :
    ∀ j < (p.run.chain n hn).n, ∀ t ∈ (p.run.chain n hn).arc j,
      let y := (p.run.chain n hn).piece (p.state n a) j t
      Balanced (atOrigin f) r.accumulated r.δ (f.i.stopLength (n+1)) (-t) y ∧
        Trajectory.Body.Safe β J (-t) y := by
  obtain ⟨ha,s,hs⟩ := hs
  have he := f.i.stop_separation h.length (show n ≤ f.i.last by omega)
  have hp := (p.run.gauge n hn).pos
  have hw := h.tests n hn
  have hf := h.follows n hn
  obtain ⟨F,hF⟩ := hw.mean.signals hw.tube hf hw.incoming h.beta he.2 h.size h.rate hs
    (hw.pair he.1 he.2 _ hf s _ _ hs)
  have hlt : f.i.stopLength (n+1) < f.i.stopLength n := by linarith only [he.1,hp]
  have hh := hF.tests hw.tube hf h.beta he.2 hlt (p.run.gauge n hn)
  intro j hj t ht
  obtain ⟨ht',hb⟩ := hh.close hw.ready hf he.1 he.2 h.clock ha
  have hu := (ht'.gate hw.gain (hf.2.1 (p.state n a)).count he.2).reach hj ht
  obtain ⟨v,l,hp,hread,_⟩ := ht'.within j hj t ht hu
  exact ⟨hb j hj t ht hu,hp.valid⟩

theorem Control.top_balanced (h : p.Control J A H r) (hz : (p.plan A).Safe a) :
    Balanced (atOrigin f) r.accumulated r.δ (f.i.stopLength 1)
      (Critical.scale f.i.last) (h.topState a) ∧
    Trajectory.Body.Safe β J (Critical.scale f.i.last) (h.topState a) := by
  have hn : 0 < f.i.last+1-k := by have := h.last; omega
  have ht := p.run.cut_valid h.length h.last
  have hs := h.stem (Nat.le_of_lt hn) hz.1 (fun i hi => hz.2 i (hi.trans (Nat.le_of_lt hn)))
  have hh := h.route_inside hn hs _ ht.1 _ ht.2
  rw [neg_neg] at hh
  exact hh

theorem Control.top_cube (h : p.Control J A H r) (hz : (p.plan A).Safe a) :
    matrixCube (record (scale_pos f.i.last) (h.topState a)).G (8*r.accumulated/Critical.scale f.i.last) := by
  obtain ⟨hb,hx⟩ := h.top_balanced hz
  obtain ⟨_,_,hG⟩ := values (scale_pos f.i.last) _ hx.toInside
  have hn : 0 < f.i.last+1-k := by have := h.last; omega
  have hp : 0 < f.i.stopLength 1 := (p.run.gauge 0 hn).pos
  have hL : Critical.scale f.i.last ≤ 2*f.i.stopLength 1 := by
    rw [Cutoff.stopLength]; linarith only [f.i.length_pos]
  rw [hG]
  apply cube
  refine hb.matrix.trans ?_
  rw [div_le_div_iff₀ hp (scale_pos _)]
  linarith only [mul_le_mul_of_nonneg_left hL r.positive.le]

end Walk
end Critical.Shield.Method.Vary.MatrixStart
