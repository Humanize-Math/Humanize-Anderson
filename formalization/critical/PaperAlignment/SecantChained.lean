import PaperAlignment.SecantLift
import PaperAlignment.SecantAssembly

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantChainedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))

def ZeroMassTrack (v : Gauge W φ m B L) (J R T : ℝ) (p z : State) (c : ℝ → ℝ) : Prop :=
  (∃ h : ℝ≥0, LipschitzWith h c) ∧
  ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low L T) (high L T) ∧
    Trajectory.Body.Safe β J L (Chord.atMass p z (t,c t)) ∧
    Interior (v.sample (Chord.atMass p z (t,c t))) P R 0

theorem ChordStrip.zero_mass (h : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z) :
    ∃ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c := by
  have he := Chord.safe_ends hx hz v.pos
  obtain ⟨κ,C,hd⟩ := h.motion he
  obtain ⟨_,c,hc,ht⟩ := h.region.chord_select he hd
  refine ⟨c,hc,?_⟩
  intro t hh
  obtain ⟨hm,_,hi⟩ := ht t hh
  have hs := he.safe h.region.range h.region.small h.region.positive h.region.inside
  exact ⟨hm,hs (t,c t) ⟨hh,Ioo_subset_Icc_self hm⟩,hi⟩

def ChordFlows (v : Gauge W φ m B L) (J R T : ℝ) (p z : State) (m₀ : Coordinates.Kinetic)
    (x₁ x₂ : Fast) (N K δ d ξ H : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := count N
    ∃ (F : ℕ → State → Fast) (u : ℕ → Fast), u 0 = x₁ ∧ u k = x₂ ∧
      ∀ i < k,
        let a := chordAnchor p z k i
        let f := fun t => F i (Chord.atMass p z (segmentAt k i t,c (segmentAt k i t)))
        (∀ t ∈ Icc (0:ℝ) 1, ‖Chord.mat p z (segmentAt k i t)-a‖ ≤ (L^4)⁻¹) →
        Meter.FlowPiece μ₀ a m₀ f (GridLine.part k*(clock z-clock p))
          (GridLine.part k • (kinetic z-kinetic p)) N K δ d ξ ∧
          ‖u (i+1)-f 1‖ + ‖f 0-u i‖ ≤ H

theorem ChordStrip.integrate (h : v.ChordStrip J R A T) (hn : 2 ≤ N) (hu : L ≤ 2*N)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hp : ‖m₀-kinetic p‖ ≤ N^(-ε)) (hq : ‖m₀-kinetic z‖ ≤ N^(-ε))
    (hc : Meter.Control D₀ C) (hξ : 2*ξ+δ ≤ ε) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hf : v.ChordFlows J R T p z m₀ (Secant.normalize N Y₁ U₁) (Secant.normalize N Y₂ U₂)
      N K δ D₀ ξ H) :
    ‖(U₂-U₁)-(kinetic z-kinetic p)‖ + N⁻¹*|(Y₂-Y₁)-(clock z-clock p)| ≤
      2*(lineCost C D₀ K*N^(-δ))*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) +
        2*((count N:ℝ)*H)/N := by
  obtain ⟨c,hc'⟩ := h.zero_mass hx hz
  obtain ⟨F,u,h₁,h₂,hd⟩ := hf c hc'
  have he := Chord.safe_ends hx hz v.pos
  have hn' : 0 < N := by linarith
  have hh (i : ℕ) (hi : i < count N) :=
    hd i hi (fun _ ht => chord_local he hn' hu h.narrow i ht)
  let f (i : ℕ) (t : ℝ) :=
    F i (Chord.atMass p z (segmentAt (count N) i t, c (segmentAt (count N) i t)))
  have hb := join_flow (μ:=μ₀) (F:=f) (u:=u) (y:=clock z-clock p) (G:=kinetic z-kinetic p)
    (H:=H) (GridLine.size hn hK).1 (fun _ hi => chord_measured hp hq hi) hc
    (by linarith only [hn]) hξ (zero_lt_one.trans_le hK) hδ
    (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  rw [h₁,h₂] at hb
  exact chain_secant hn hb

end Gauge
end Critical.Shield.Method.Vary
