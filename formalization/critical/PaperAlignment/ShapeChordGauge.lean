import PaperAlignment.ShapeChordDry

/-! The physical initial potential chord on the dry event, allowing
changes of both gauges and profiles. The two moving records and the
base record have the same smoothing scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ ρ : UnitTorusMollifier}
  {β N K B J A : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open MeanPath Critical.Shape Outer.Start TwoLoop.Return.FinitePart
variable {w v : Input} {s : Gauge W ρ m B A} {z : ℕ → Ω}

def shapeJet (φ ψ : UnitTorusMollifier) (h : s.Room w) (v : Input) (l : ℝ) (z : ℕ → Ω) :=
  multiplication (v.2.1.1 • (1:Field) - v.2.1.2.1 • h.noise z)
    - l • shapeSource φ ψ (Seed.copy W 0) h.data.i w.2.1.2.1 z

theorem shape_initial (φ ψ : UnitTorusMollifier)
    {t l : ℝ} {a b θ : ℕ → ℝ} {x y : ℕ → Input}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : ∀ n, a n ∈ Icc (0:ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0:ℝ) 1)
    {s : Gauge W (segment φ ψ t ht) m B A}
    {u : ∀ n, Gauge W (segment φ ψ (a n) (ha n)) m B A}
    {r : ∀ n, Gauge W (segment φ ψ (b n) (hb n)) m B A}
    (h : s.Room w) (hx : ∀ n, (u n).Room (x n)) (hy : ∀ n, (r n).Room (y n))
    (h₁ : ∀ n, (hx n).data.i.ε = h.data.i.ε) (h₂ : ∀ n, (hy n).data.i.ε = h.data.i.ε)
    (hc : Chord θ a b t l) (hv : Chord θ x y w v) :
    ∀ᵐ z ∂ν₀, h.Dry z →
      Chord θ (fun n => (u n).potentialAt 0 (x n) z) (fun n => (r n).potentialAt 0 (y n) z)
        (s.potentialAt 0 w z) (h.shapeJet φ ψ v l z) := by
  have hm : Chord θ (fun n => (x n).2.1.1) (fun n => (y n).2.1.1) w.2.1.1 v.2.1.1 :=
    ⟨hv.ne,hv.fst.snd_nhds.fst_nhds.fst_nhds,hv.snd.snd_nhds.fst_nhds.fst_nhds,
      hv.vel.snd_nhds.fst_nhds.fst_nhds⟩
  have hg : Chord θ (fun n => (x n).2.1.2.1) (fun n => (y n).2.1.2.1) w.2.1.2.1 v.2.1.2.1 :=
    ⟨hv.ne,hv.fst.snd_nhds.fst_nhds.snd_nhds.fst_nhds,
      hv.snd.snd_nhds.fst_nhds.snd_nhds.fst_nhds,hv.vel.snd_nhds.fst_nhds.snd_nhds.fst_nhds⟩
  filter_upwards [sample_chord φ ψ h.data.i.positive ht (Seed.copy W 0) ha hb hc,
    initial_shape_chord φ ψ (Seed.copy W 0) h.data.i ht ha hb hc hm hg] with z hz h₀
  intro hd
  have hl := h.shape_dry hd hx h₁ hv.fst hz.fst
  have hr := h.shape_dry hd hy h₂ hv.snd hz.snd
  rw [h.dry_value hd,raw_sample]
  refine ⟨h₀.ne,h₀.fst.congr' hl,h₀.snd.congr' hr,h₀.vel.congr' ?_⟩
  filter_upwards [hl,hr] with n hn hn'
  rw [hn,hn']

end Critical.Shield.Method.Vary.Gauge.Room
end