import PaperAlignment.WaveGauge
import PaperAlignment.WaveCapLast
import PaperAlignment.WaveMeasured

/-! A clock estimate at a prescribed section of the original physical course.
Both the microscopic mesh and the post-insertion choices are unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L R A H : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath
variable {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Return TwoLoop.Physical

def physicalClock (P : ProbabilityMeasure Ω) (G : KineticMatrix)
    (a : Course (Space Ω) m) (l : ℕ) (u : ℝ) :=
  let V := courseField a l u
  let Z := TwoLoop.Physical.matrix (fun k => ∫ z, obs k (V z) ∂supply P)
  Real.sqrt (G+Z).det / (d₀*variance (Alarm.Kernel.constant V) (supply P))

theorem sample_clock {k : ℕ} (z : Record.Box) (hL : 0 ≤ L)
    (g : Gauge W φ m B (scale k)) (l : ℕ) (u : ℝ) :
    g.observedClock (state k z) l u =
      physicalClock P (z.point k L hL).G (g.sample (state k z)) l u := by
  unfold Gauge.observedClock physicalClock
  rw [state_matrix]
  rfl

theorem box_clock {k : ℕ} (z : Record.Box) (hL : 0 ≤ L) :
    Trajectory.Body.clock (state k z) =
      (z.point k L hL).i.y*Real.sqrt (z.point k L hL).G.det := by
  have he := clock_eq (scale_pos k) _ (state_inside k z)
  rw [state_record] at he
  rw [Trajectory.Body.clock,← he,state_matrix]
  rfl

def RecordedWaves (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) (hL : 0 ≤ L) : Prop :=
  ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ (z : Record.Box),
    let p := z.point k L hL
    ∀ (r : Mesh q.setup (scale k) (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B (scale k) p.i),
      Fits q.setup (scale k) ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
      matrixCube p.G (1/Real.sqrt (scale k)) →
      |p.i.y*Real.sqrt p.G.det/scale k - 1| ≤ 2*β/1000 →
      let a := Tilt.course W φ m p r h p.c
      Half.Domain W φ m L B J A a →
        ∃ l < r.k, -2*β*scale k ∈ r.arc l ∧
        1 ≤ physicalClock P p.G a l (-2*β*scale k) ∧
        |couplingClock (physicalClock P p.G a l (-2*β*scale k)) - 2*β*scale k -
          (couplingClock (p.i.y*Real.sqrt p.G.det) - scale k +
            Trajectory.paperCoefficient φ (Trajectory.Chart.entries p.G))| ≤ D * scale k^(-δ)

theorem recorded_waves [StandardBorelSpace Ω] [Nonempty Ω]
    (hL : 0 ≤ L) (hl : L = 2)
    (hr : Trajectory.Chart.SeedRange φ (Seed.copy W 0) β L B)
    (hd : Tilt.Data W φ m L B J A rates tail H)
    (hw : ∀ᶠ R in atTop, ∀ᶠ K in atTop, AtWave W φ m B K R) :
    RecordedWaves W φ m L B J A hL := by
  obtain ⟨R,hR,ha⟩ := (hw.and (eventually_gt_atTop (A/5))).exists
  obtain ⟨K,hK,hc⟩ := (hR.and (eventually_gt_atTop
    (massLimit (L+1) B A φ.exists_initialNoiseTest_scale.choose))).exists
  obtain ⟨δ,C,hδ,_,_,ht⟩ := hK
  have hr' : Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B := by rwa [← hl]
  refine ⟨C,δ,hδ,?_⟩
  filter_upwards [scale_tendsto.eventually ht,
    scale_tendsto.eventually (survey_gauges (m:=m) hr' hd.close),
    scale_tendsto.eventually (survey_through (R:=R) hd (by linarith only [ha])),
    (Real.tendsto_exp_atTop.comp scale_tendsto).eventually
      (eventually_gt_atTop (2*(φ.radius+3)))] with k h₀ h₁ h₂ h₃
  intro z p r h hf hp hG hY a hb
  obtain ⟨g⟩ := h₁
  obtain ⟨s,hs⟩ := g.box_sample z hL hl r h
  have ht' : Through a P (-β*scale k) R :=
    h₂ a p.size.length p.size (Tilt.grid_pos h r) hb
  have hm := Tilt.mass_at_zero p r h hf hp hd.close
    (by rw [p.size.length]; exact h₃) hc hb.1
  have hz := box_safe z hL hl hm hY hG
  obtain ⟨l,hl',hy,hv,he⟩ := h₀ s hz (hs.symm ▸ ht')
  rw [sample_clock z hL,box_clock z hL,hs,state_matrix] at he
  rw [sample_clock z hL,hs] at hv
  rw [hs] at hl' hy
  exact ⟨l,hl',hy,hv,he⟩

end Critical.Shield.Method.Vary
