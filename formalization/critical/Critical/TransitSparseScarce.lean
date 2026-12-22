import Critical.SpatialKernelGauge
import Critical.TransitSparseMatched
import Critical.TransitMomentQuarter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseScarceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
open Spatial RealAxis.HeatSymbol
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}  {i j : ℕ} {u r t : ℝ}


open Alarm.OffBall

/-- All the local inverse and mask failures at the actual observation.
The trusted height data stop one dyadic scale earlier. -/
def DelayedScarcity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :=
  ∃ γ₀ > (0:ℝ), ∀ b γ d K : ℝ, 0 < b → 0 < γ → γ ≤ γ₀ → 0 < d → d ≤ 1 → 1 ≤ K →
    ∃ H : ℝ, ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (h : s.Room w), s.Shot y → w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ → -A/100 ≤ y →
      Through (s.rolling (-w.1) w.2.1) P (y-Real.log 2) R →
      Rare h.indexed W (s.grid.firstFace y) y b γ d K H

private theorem quarter_scarce (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000) :
    ∀ᶠ l in atTop, ∀ J : ℝ, ScarceAt W φ m 2 B J ((rateAt l).height φ β J) := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_closed W φ m 2 (by norm_num) d hB hT] with l he
  intro J
  obtain ⟨e,h,_⟩ := he J
  exact scarcity h (by norm_num) hB d hc hT hh hK hk' hm

theorem delayed_scarcity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, DelayedScarcity W φ m B J R := by
  obtain ⟨l,he,hi⟩ := ((quarter_scarce W φ m hB d hc hT hh hδ hu).and
    (all_inward_quarter W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  filter_upwards [hi] with R hR
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hR]
    with J hJ
  obtain ⟨γ₀,hγ₀,hr⟩ := he (2*J)
  refine ⟨γ₀,hγ₀,?_⟩
  intro b γ d K hb hγ hγ' hd hd' hK
  obtain ⟨H,hH⟩ := hr b γ d K hb hγ hγ' hd hd' hK
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hg.and (hJ.and hH))
  refine ⟨H+((⌈3*K⌉₊:ℝ)+1),?_⟩
  filter_upwards [eventually_ge_atTop T] with A ha s w y h p hw hf hx hR
  obtain ⟨⟨g⟩,hi,hh⟩ := ht _ (ha.trans hw.1)
  let a := g.sample w.2.1
  let j := s.grid.firstFace (y-Real.log 2)
  have he : Inward a P R ((rateAt l).height φ β (2*J)) := hi _ (g.at_length _) (g.valid hw.2.2)
  have ha : Through a P (y-Real.log 2) R :=
    (s.through g w.2.1 hw.1 hf (h.earlier_high p hu)).mp hR
  obtain ⟨hd,hf'⟩ := h.delayed p g hw.1 hf hx hu
  have hh₀ : 5*R < (rateAt l).height φ β (2*J) := by
    linarith only [he.gap,he.large]
  have hb (i : ℕ) (hi : i ≤ a.r.k) (t : ℝ) (hv : t ∈ a.r.arc i)
      (ht : t ≤ y-Real.log 2) :
      |heightAt a P i t| < (rateAt l).height φ β (2*J) * a.i.variance :=
    (ha i hi t hv ht).trans_lt (mul_lt_mul_of_pos_right hh₀ a.i.variance_pos)
  have hc : withinCap a P ((rateAt l).height φ β (2*J) * a.i.variance) j :=
    fun i hi t ht => hb i (hi.le.trans hf'.bound) t ht
      (ht.2.trans ((a.r.logPoint_mono hi).trans hf'.inside.1))
  refine hd.rare (h.indexed_length.trans_le (hw.1.trans_eq (g.at_length _).symm)) hK ?_
  exact hh (g.at_length _) (g.valid hw.2.2) hf' (he.reliable.2 _ hf'.bound hc)
    ⟨hc,fun t ht ht' => hb _ hf'.bound t ht ht'.le,
      (hb j hf'.bound _ hf'.inside le_rfl).le.trans
        (le_add_of_nonneg_right (sq_nonneg _))⟩

end Gauge
end Critical.Shield.Method.Vary
