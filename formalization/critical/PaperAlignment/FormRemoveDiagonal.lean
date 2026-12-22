import PaperAlignment.FormArcStage
import PaperAlignment.FormFrame

/-! Simultaneous removal of countably many expensive exceptional sets with at most a fixed factor of loss. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rareSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace Removal

def Cheap (P : ProbabilityMeasure Ω) (f : ℕ → Frame Ω m) (p : ℝ)
    (F : ℕ → ℕ → Set (ℕ → Ω)) :=
  ∀ j, ∀ᶠ n in atTop, (Seed.product P : Measure (ℕ → Ω)).real (F j n) ≤ Real.exp (-(p+2)*(f n).a.i.length)

theorem half (i : ℕ) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (hE : SourcePrice P f p E) {F} (hF : Cheap P f p F) :
    ∀ᶠ n in atTop,
      (ν₀).real (⋃ j ∈ Finset.range i, F j n) ≤ (ν₀).real (E n)/2 := by
  obtain ⟨_,e,he,h⟩ := hE
  have hf : ∀ᶠ n in atTop, ∀ j ∈ Finset.range i, (ν₀).real (F j n) ≤
      Real.exp (-(p+2)*(f n).a.i.length) :=
    (eventually_all_finset _).mpr (fun j _ => hF j)
  filter_upwards [h,he.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually_ge_atTop (2*(i:ℝ)),hf] with n hn hen hi hfn
  let L := (f n).a.i.length
  have hp := (f n).a.i.length_pos
  have hb : (2*(i:ℝ))*Real.exp (-(p+2)*L) ≤ Real.exp (-((p+e n)*L)) := by
    refine (mul_le_mul_of_nonneg_right
      (hi.trans (by linarith only [Real.add_one_le_exp L] : L ≤ Real.exp L)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hen.le (show 0 ≤ L from hp.le)]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hfn).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (i:ℝ)*Real.exp (-(p+2)*L) ≤ _
  linarith only [hb.trans hn]

theorem diagonal {S : Type} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (E : ℕ → Set S) (hE : ∀ n, MeasurableSet (E n)) (F : ℕ → ℕ → Set S)
    (h : ∀ i, ∀ᶠ n in atTop, μ.real (⋃ j ∈ Finset.range i, F j n) ≤ μ.real (E n)/2) :
    ∃ Z : ℕ → Set S, (∀ n, MeasurableSet (Z n) ∧ Z n ⊆ E n ∧ μ.real (E n)/2 ≤ μ.real (Z n)) ∧
      ∀ j, ∀ᶠ n in atTop, ∀ z ∈ Z n, z ∉ F j n := by
  classical
  let D (n i : ℕ) := ⋃ j ∈ Finset.range i, F j n
  let good (n i : ℕ) := μ.real (D n i) ≤ μ.real (E n)/2
  let k n := Nat.findGreatest (good n) n
  have hk (n) : good n (k n) := by
    apply Nat.findGreatest_spec (P := good n) (Nat.zero_le n)
    simpa [good,D] using (div_nonneg (show 0 ≤ μ.real (E n) from measureReal_nonneg) (by norm_num : (0:ℝ) ≤ 2))
  let C n := toMeasurable μ (D n (k n))
  refine ⟨fun n => E n \ C n,fun n => ⟨(hE n).diff (measurableSet_toMeasurable _ _),
    Set.diff_subset,?_⟩,?_⟩
  · have he : μ.real (C n) = μ.real (D n (k n)) :=
      congrArg ENNReal.toReal (measure_toMeasurable (μ := μ) (D n (k n)))
    have hu := (measureReal_mono (μ := μ) (show E n ⊆ (E n \ C n) ∪ C n from
      fun z hz => by by_cases hc : z ∈ C n; exact .inr hc; exact .inl ⟨hz,hc⟩)).trans
        (measureReal_union_le _ _)
    linarith only [hu,he,show μ.real (D n (k n)) ≤ μ.real (E n)/2 from hk n]
  · intro j
    filter_upwards [eventually_ge_atTop (j+1),h (j+1)] with n hn h₁ z hz h₂
    have hh : j+1 ≤ k n := Nat.le_findGreatest (P := good n) hn h₁
    exact hz.2 (subset_toMeasurable μ _ (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hh,h₂⟩))

end Removal
end Critical.Shield.Alarm.Selection
