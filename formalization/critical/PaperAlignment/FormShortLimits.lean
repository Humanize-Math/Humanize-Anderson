import PaperAlignment.FormFinal
import PaperAlignment.FormShortSquares

/-! Simultaneous row estimates and weighted control for the prescribed smoothing. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance shortFieldLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ShortSquareAt [ζ₀ : PrefixWidth] (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) (hθ : 0 < θ) : Prop :=
  ∀ (J : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → CappedVisits W φ v J rates →
    Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, AtCost v p E →
      (∃ b : ThermalChoice W φ v H p E, b.square hθ) ∧
      ∀ (A : ℕ → Set (Space Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, Shielded W φ (v n) (A n) (κ n) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*length v n)*(supply P).real (A n) ≤ (supply P).real (E n)) →
        ∃ b : ThermalChoice W φ v H p E, b.profile = 0 ∧ b.square hθ

theorem selection_short_closed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (d : Family m) (hc : Clipping W φ H B) :
    ∀ᶠ l in atTop, ∀ [ζ₀ : PrefixWidth],
      ShortSquareAt W φ m L B H (rateAt l) ζ₀.pos := by
  obtain ⟨K,hK,hu,h⟩ := alarm_budget q.beta hβ
  have hx : 8*(10*q.setup.δ)*K < 1/100 := by
    change 8*(10*q.δ)*K < 1/100
    linarith only [mul_le_mul_of_nonneg_right hδ (zero_le_one.trans hK),h]
  filter_upwards [MeanPath.fixed_points W φ m L hL d hB talenti_sharp_sobolev_four] with l hl
  intro ζ₀ J v hv ha hs p hp hH E hE
  have hσ := ζ₀.pos
  have hσ' := ζ₀.bound
  obtain ⟨f₀,hf₀,hw₀⟩ := Alarm.Selection.coupled_window W φ m L B J d.profiles d.moving
  obtain ⟨e₀,hef₀,hez₀,he₀,_⟩ := hl J f₀ hf₀
  obtain ⟨u,huz,hthermal⟩ := hw₀ he₀ hef₀ hez₀.le
  obtain ⟨f,hf,hw⟩ := Alarm.Selection.row_control hσ hσ' W φ m L B J d
  obtain ⟨e,hef,hez,he,hm⟩ := hl J f hf
  have hrow := hw he hef hez.le
  have htr := MeanPath.trusted hL hB d hh hK hx talenti_sharp_sobolev_four he (hm K hu)
  have ho : ∀ᶠ n in atTop, ObservedRecord W φ q m L B J (rateAt l) (v n).p (v n).j := by
    filter_upwards [ha,hv.eventually htr] with n hn ht
    have hu := ht (v n).p rfl hn.1 ((v n).j+1) (v n).inside hn.2
    exact ⟨hn.1,fun i hi => hu i (Nat.lt_succ_of_lt hi),hn.2⟩
  exact ⟨he.thermal_choose_squares hthermal huz hL hB d hσ' hrow hv ho hs hp hH.le hc hE,
    fun _ _ _ hk hg hA => he.thermal_choose_conditional_squares hthermal huz hL hB d hσ' hrow hv ho hs hp hH hc hE hk hg hA⟩


end Critical.Shield.Method
