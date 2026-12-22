import PaperAlignment.FinitePath
import Critical.MeterPhysicalRule

import PaperAlignment.WaveRun

/-! Read the reciprocal clock at R = exp(-2βN), while the scalar cap
is only required at d = exp(-βN). -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance waveCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return

open Trajectory (Rules)
variable {rates : Contact.Rates} {tail : TailRange}

def WaveClocks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) : Prop :=
  ∃ (rates : Contact.Rates) (K δ C : ℝ), 0 < δ ∧ δ ≤ 1/100 ∧
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N) {x : State},
      Trajectory.Body.Safe β J N x → Through (s.sample x) P (-β*N) R →
        let Aligned := fun (p : s.TreeData x K N δ) => p.Aligned (-β*N) rates J
        (∃ p : s.TreeData x K N δ, Aligned p ∧ p.finish = -2*β*N) ∧
        ∀ p : s.TreeData x K N δ, Aligned p → 1 ≤ p.finalValue ∧ |p.clockDifference| ≤ C * N^(-δ)

theorem wave_clocks (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (hβ : β ≤ 1/100000000)
    (hg : ∀ r : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) :
    WaveClocks W φ m B J R := by
  obtain ⟨K₁,δ₀,hδ,ht⟩ := (((Gauge.deep_box_control h hb d).tensor h hb d).trees h hb d).produce hb hβ
  obtain ⟨K₂,he⟩ := Gauge.TreeData.uniform_clock h hb d hj (by linarith only [hβ])
  let r := Gauge.physicalRule W φ m B J R (le_max_left 1280 (max K₁ K₂))
    (lt_min hδ (by norm_num : (0:ℝ) < 1/100)) zero_lt_one
  have hd : r.δ ≤ 1/100 := min_le_right _ _
  have hk : max K₁ K₂ ≤ r.K := le_max_right _ _
  obtain ⟨C,hC⟩ := he r ((le_max_right _ _).trans hk) hd
  refine ⟨rates,r.K,r.δ,C,r.power,hd,?_⟩
  filter_upwards [hC,hg r,ht r ((le_max_left _ _).trans hk) (min_le_left _ _) R (hg r),
    Gauge.TreeData.operator_value h hb d hj r hd,
    eventually_gt_atTop (0:ℝ)] with N hu hg' hw hv hn
  intro s x hx hc Aligned
  have ht' := mul_neg_of_neg_of_pos (neg_lt_zero.mpr q.beta) hn
  have hi := hg'.inward s le_rfl hx
  have hn' : N ≤ 2*N := by linarith only [hn]
  refine ⟨hw s hx hc,?_⟩
  intro p hp
  obtain ⟨e,_,_,_,he'⟩ := hv le_rfl hn' hx hi hc ht' p hp
  exact ⟨he' ▸ e.run.large _ le_rfl,hu le_rfl hn' hx hi hc ht' p hp⟩

end Critical.Shield.Method.Vary
