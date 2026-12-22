import PaperAlignment.ShapeRadialStop
import PaperAlignment.ShapeAlarmTrusted

noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segInward : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

variable {rates : Contact.Rates} {L κ : ℝ}
open TwoLoop.Return.FinitePart (segment)
variable {e : TailRange}

theorem segment_inward (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hm : 1 < (β/6)^(1/4:ℝ)*K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : SegmentPeelControl W φ ψ q m L B J κ rates e) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a → ∀ R > 100*(radialPrice m P rates+1),
        40 ≤ R → 6*R ≤ κ → Inward a P R κ := by
  filter_upwards [segment_stopped d.profiles d.moving h,segment_trusted hl hb d hh hk hm hk' hT h,
    segment_tie_eventually W φ ψ m L B J d.profiles] with N h₁ h₂ h₃
  intro t₀ ht₀ a ha hr R hR hp hA
  have ht := h₂ ht₀ a ha hr
  refine ⟨hp,hA,⟨h₃ ht₀ a ha hr,ht⟩,?_⟩
  intro y hs j hj i hi t hmem hty
  have hu := hs.near (by linarith only [hp]) hA hj
  have he := h₁ ht₀ a ha hr j hj.bound y hj.inside hu (ht j hj.bound hu.1)
  rw [height_eq,height_eq]
  exact he.radial hR hi hmem hty

theorem segment_all_inward (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l : ℝ in atTop, ∀ᶠ R in atTop, ∀ J κ : ℝ, 6*R ≤ κ →
      ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ a : Course (Space Ω) m,
      a.i.length = N → AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a →
        Inward a P R κ := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [segment_peel_control W φ ψ m L hl d hb hT] with l he
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ)] with R hR hp
  intro J κ hκ
  obtain ⟨e,h⟩ := he J κ
  filter_upwards [segment_inward hl hb d hh hK hm hk' hT h] with N hN t₀ ht₀ a ha hr
  exact hN ht₀ a ha hr R hR hp hκ

end Critical.Shield.Method.MeanPath
