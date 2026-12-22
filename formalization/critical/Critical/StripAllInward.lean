import Critical.StripInward
import Critical.RadialUnconditional
import Critical.RadialOpened

/-! The inward comparison holds simultaneously at every earlier
observation radius on the physical record. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

variable {rates : Contact.Rates} {L : ℝ} {e : TailRange}

theorem inward (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hT : TalentiSharpSobolev4) (h : PeelControl W φ q m L B J rates e)
    (hmean : PrefixMode W φ q m L B J K rates) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ R > 100*(radialPrice m P rates+1),
        40 ≤ R → 6*R ≤ rates.height φ β J → Inward a P R (rates.height φ β J) := by
  filter_upwards [stopped d.profiles d.moving h,trusted hl hb d hh hk hk' hT h hmean,
    tie_eventually W φ m L B J d.profiles] with N h₁ h₂ h₃
  intro a ha hr R hR hp hA
  have ht := h₂ a ha hr
  refine ⟨hp,hA,⟨h₃ a ha hr,ht⟩,?_⟩
  intro y hs j hj i hi t hmem hty
  have hu := hs.near (by linarith only [hp]) hA hj
  have he := h₁ a ha hr j hj.bound y hj.inside hu (ht j hj.bound hu.1)
  rw [height_eq,height_eq]
  exact he.radial hR hi hmem hty

theorem all_inward (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m,
      a.i.length = N → AdmissibleRecord W φ q m L B J a →
        Inward a P R ((rateAt l).height φ β J) := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_closed W φ m L hl d hb hT] with l he
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ)] with R hR hp
  filter_upwards [Vary.large_height φ (rateAt l) q.beta (2*R)] with J hJ
  obtain ⟨e,h,hmean⟩ := he J
  filter_upwards [inward hl hb d hh hK hk' hT h (hmean K hm)] with N hN
  intro a ha hr
  exact hN a ha hr R hR hp (by linarith only [hJ,hp])

end Critical.Shield.Method.MeanPath
