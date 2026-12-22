import PaperAlignment.FormPaper
import PaperAlignment.FormSquares

/-! Selection and local energy under one set of caps for every
fixed heat constant, including the conditional case. -/

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance fixedPointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β B : ℝ} {q : Plan β}

open Alarm Topology Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan
namespace MeanPath

theorem fixed_points (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J f : ℝ, 0 < f →
      ∃ e : TailRange, e.f = f ∧ e.z = 1 ∧ PeelControl W φ q m L B J (rateAt l) e ∧
        ∀ K : ℝ, 1 < (β/6)^(1/4:ℝ)*K → PrefixMode W φ q m L B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m L b.profiles b.moving hb
  filter_upwards [eventually_ge_atTop D] with l hD

  intro J f hf
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m L B J (rateAt l)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨f,1,c,hf,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m L B J e b.profiles b.moving hl hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (first W φ m L J _ b.profiles b.moving hb hu)
    hp (h J _ e (hD.trans (le_max_right _ _)) hu)
  obtain ⟨_,h'⟩ := ht.prefix
  exact ⟨e,rfl,rfl,ht,fun _ hK => h'.mixedMode hb b hK (ht.mixed hb b)
    (fun _ => ht.retained_anchors hb b)⟩

end MeanPath
end Critical.Shield.Method


namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 150000
variable {p : ℝ} {γ : ℕ → ℝ} {A : ℕ → Set (Space Ω)}
open MeanPath

variable {θ : ℝ}

def SquareSelectionAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) (hθ : 0 < θ) : Prop :=
  ∀ (J : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → CappedVisits W φ v J rates →
    Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, AtCost v p E →
      (∃ b : PaperChoice W φ v H p E, b.square hθ) ∧
      ∀ (A : ℕ → Set (Space Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, Shrink W φ (v n) (A n) (κ n) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*length v n)*(supply P).real (A n) ≤ (supply P).real (E n)) →
        ∃ b : PaperChoice W φ v H p E, b.profile = 0 ∧ b.square hθ

theorem selection_squares_closed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (d : Family m) (hc : Clipping W φ H B) :
    ∀ᶠ l in atTop, ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/16 →
      SquareSelectionAt W φ m L B H (rateAt l) hσ := by
  obtain ⟨K,hK,hu,h⟩ := alarm_budget q.beta hβ
  have hx : 8*(10*q.setup.δ)*K < 1/100 := by
    change 8*(10*q.δ)*K < 1/100
    linarith only [mul_le_mul_of_nonneg_right hδ (zero_le_one.trans hK),h]
  filter_upwards [MeanPath.fixed_points W φ m L hL d hB talenti_sharp_sobolev_four] with l hl
  intro σ hσ hσ' J v hv ha hs p hp hH E hE
  obtain ⟨f,hf,hw⟩ := Alarm.Selection.row_control hσ hσ' W φ m L B J d
  obtain ⟨e,hef,hez,he,hm⟩ := hl J f hf
  have hrow := hw he hef hez.le
  have htr := MeanPath.trusted hL hB d hh hK hx talenti_sharp_sobolev_four he (hm K hu)
  have ho : ∀ᶠ n in atTop, ObservedRecord W φ q m L B J (rateAt l) (v n).p (v n).j := by
    filter_upwards [ha,hv.eventually htr] with n hn ht
    have hu := ht (v n).p rfl hn.1 ((v n).j+1) (v n).inside hn.2
    exact ⟨hn.1,fun i hi => hu i (Nat.lt_succ_of_lt hi),hn.2⟩
  exact ⟨he.choose_squares hL hB d hσ' hrow hv ho hs hp hH.le hc hE,
    fun _ _ _ hk hg hA => he.choose_conditional_squares hL hB d hσ' hrow hv ho hs hp hH hc hE hk hg hA⟩

theorem paper_selection_squares (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L H : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000) (hδ : q.δ ≤ β)
    (hh : 103 < m.H) (d : Family m) :
    ∀ᶠ B in atTop, ∀ᶠ l in atTop, ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/16 →
      SquareSelectionAt W φ m L B H (rateAt l) hσ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),OffBall.clipping W φ hH] with B hB hc
  exact selection_squares_closed W φ m L hL hB hβ hδ hh d hc

end Critical.Shield.Method

#print axioms Critical.Shield.Method.paper_selection_squares