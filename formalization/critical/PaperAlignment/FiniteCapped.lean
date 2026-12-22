import PaperAlignment.FinitePath
import Critical.MeterPhysicalRule

/-! The cap at exp(-βN) supplies every hypothesis of the clock estimate.
The measured scale exp(-N/100) is unchanged throughout the dyadic interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance clockCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def CappedClocks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) : Prop :=
  ∃ (rates : Contact.Rates) (K δ C : ℝ), 0 < δ ∧ δ ≤ 1/100 ∧
    ∀ᶠ N in atTop, ∀ {L : ℝ} (s : Gauge W φ m B L) {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x → Through (s.sample x) P (-β*N) R →
        let Aligned := fun (p : s.TreeData x K N δ) => p.Aligned (-β*N) rates J
        (∃ p : s.TreeData x K N δ, Aligned p ∧ p.finish = -N/100) ∧
        ∀ p : s.TreeData x K N δ, Aligned p → |p.clockDifference| ≤ C * N^(-δ)

theorem capped_clocks (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (hβ : β ≤ 1/100000000)
    (hg : ∀ r : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) :
    CappedClocks W φ m B J R := by
  obtain ⟨K₁,δ₀,hδ,ht⟩ := (((Gauge.box_control h hb d).tensor h hb d).trees h hb d).produce hb hβ
  obtain ⟨K₂,he⟩ := Gauge.TreeData.uniform_clock h hb d hj (by linarith only [hβ])
  let r := Gauge.physicalRule W φ m B J R (le_max_left 1280 (max K₁ K₂))
    (lt_min hδ (by norm_num : (0:ℝ) < 1/100)) zero_lt_one
  have hd : r.δ ≤ 1/100 := min_le_right _ _
  have hk : max K₁ K₂ ≤ r.K := le_max_right _ _
  obtain ⟨C,hC⟩ := he r ((le_max_right _ _).trans hk) hd
  refine ⟨rates,r.K,r.δ,C,r.power,hd,?_⟩
  filter_upwards [hC,hg r,ht r ((le_max_left _ _).trans hk) (min_le_left _ _) R (hg r),
    eventually_gt_atTop (0:ℝ)] with N hu hg' hw hn
  intro L s x hl hl' hx hc Aligned
  have hL : 0 < L := hn.trans_le hl
  have hy : -β*L ≤ -β*N := mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le)
  have hc' : Through (s.sample x) P (-β*L) R :=
    fun k hk t ht h₀ => hc k hk t ht (h₀.trans hy)
  obtain ⟨p,hp,hf⟩ := hw (M:=N) s hl hl' le_rfl (by linarith only [hL]) hx hc' le_rfl
    (by linarith only [hn])
  exact ⟨⟨p,⟨hp.1.trans hy,hp.2⟩,hf⟩,
    hu hl hl' hx (hg'.inward s hl hx) hc (mul_neg_of_neg_of_pos (neg_lt_zero.mpr q.beta) hn)⟩

end Critical.Shield.Method.Vary
