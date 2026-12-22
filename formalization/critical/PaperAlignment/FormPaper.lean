import PaperAlignment.FormSequence
import Critical.RadialUnconditional
import Critical.RadialTrust
import FixedMass.Talenti

/-! Selection with an arbitrary prescribed finite exponential price.
The only hypothesis on the history beyond its physical parameters
is the scalar cap through the observation. -/
noncomputable section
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

def CappedVisits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B))
    (J : ℝ) (rates : Contact.Rates) : Prop :=
  ∀ᶠ n in atTop, AdmissibleRecord W φ q m L B J (v n).p ∧
    withinCap (v n).p P (rates.height φ β J * (v n).p.i.variance) ((v n).j+1)

def SelectionAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (J : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → CappedVisits W φ v J rates →
    Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, AtCost v p E →
      Nonempty (PaperChoice W φ v H p E) ∧
      ∀ (A : ℕ → Set (Space Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, Shrink W φ (v n) (A n) (κ n) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*length v n)*(supply P).real (A n) ≤ (supply P).real (E n)) →
        ∃ b : PaperChoice W φ v H p E, b.profile = 0

theorem selection_closed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ)
    (hL : 0 ≤ L+1) (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (d : Family m) (hc : Clipping W φ H B) :
    ∀ᶠ l in atTop, SelectionAt W φ m L B H (rateAt l) := by
  obtain ⟨K,hK,hu,h⟩ := alarm_budget q.beta hβ
  have hx : 8*(10*q.setup.δ)*K < 1/100 := by
    change 8*(10*q.δ)*K < 1/100
    linarith only [mul_le_mul_of_nonneg_right hδ (zero_le_one.trans hK),h]
  filter_upwards [uniform_closed W φ m L hL d hB talenti_sharp_sobolev_four] with l hl
  intro J v hv ha hs p hp hH E hE
  obtain ⟨e,he,hm⟩ := hl J
  have htr := MeanPath.trusted hL hB d hh hK hx talenti_sharp_sobolev_four he (hm K hu)
  have ho : ∀ᶠ n in atTop, ObservedRecord W φ q m L B J (rateAt l) (v n).p (v n).j := by
    filter_upwards [ha,hv.eventually htr] with n hn ht
    have hu := ht (v n).p rfl hn.1 ((v n).j+1) (v n).inside hn.2
    exact ⟨hn.1,fun i hi => hu i (Nat.lt_succ_of_lt hi),hn.2⟩
  exact ⟨he.choose hL hB d hv ho hs hp hH.le hc hE,
    fun _ _ _ hk hg hA => he.choose_conditional hL hB d hv ho hs hp hH hc hE hk hg hA⟩

theorem paper_selection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L H : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000) (hδ : q.δ ≤ β)
    (hh : 103 < m.H) (d : Family m) :
    ∀ᶠ B in atTop, ∀ᶠ l in atTop, SelectionAt W φ m L B H (rateAt l) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),OffBall.clipping W φ hH] with B hB hc
  exact selection_closed W φ m L hL hB hβ hδ hh d hc

end Critical.Shield.Method

#print axioms Critical.Shield.Method.paper_selection