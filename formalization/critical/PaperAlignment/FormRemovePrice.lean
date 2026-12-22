import PaperAlignment.FormRemoveDiagonal
import PaperAlignment.FormFrame

/-! Simultaneous removal of countably many expensive exceptional sets with at most a fixed factor of loss. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rarePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {Z : ℕ → Set (ℕ → Ω)}

structure Reduction (P : ProbabilityMeasure Ω) (E Z : ℕ → Set (ℕ → Ω)) : Prop where
  measurable : ∀ n, MeasurableSet (Z n)
  inside : ∀ n, Z n ⊆ E n
  retained : ∀ n, (Seed.product P : Measure (ℕ → Ω)).real (E n)/2 ≤
    (Seed.product P : Measure (ℕ → Ω)).real (Z n)

theorem reduce (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (hE : SourcePrice P f p E) {F} (hF : Cheap P f p F) :
    ∃ Z : ℕ → Set (ℕ → Ω), Reduction P E Z ∧
      ∀ j, ∀ᶠ n in atTop, ∀ z ∈ Z n, z ∉ F j n := by
  obtain ⟨Z,h,hz⟩ := diagonal ν₀ E hE.1 F (fun i => half i hl hE hF)
  exact ⟨Z,⟨fun n => (h n).1,fun n => (h n).2.1,fun n => (h n).2.2⟩,hz⟩

theorem halved (u : ℝ) {v : ℝ} (hv : 0 < v) :
    Real.exp (-(u+Real.log 2/v)*v) = Real.exp (-u*v)/2 := by
  rw [neg_mul,add_mul,div_mul_cancel₀ _ hv.ne',neg_add_rev,Real.exp_add,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),← neg_mul,← div_eq_inv_mul]

theorem Reduction.price (h : Reduction P E Z)
    (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop) (he : SourcePrice P f p E) :
    SourcePrice P f p Z := by
  obtain ⟨_,e,ht,hh⟩ := he
  refine ⟨h.measurable,fun n => e n + Real.log 2/(f n).a.i.length,
    by simpa using ht.add ((tendsto_const_nhds (x := Real.log 2)).div_atTop hl),?_⟩
  filter_upwards [hh] with n hn
  rw [← add_assoc,← neg_mul,halved _ (f n).a.i.length_pos,neg_mul]
  exact (div_le_div_of_nonneg_right hn (by norm_num)).trans (h.retained n)

theorem Reduction.relative (h : Reduction P E Z)
    (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    {A : ℕ → Set (ℕ → Ω)} {γ : ℕ → ℝ} (hg : Tendsto γ atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, E n ⊆ A n ∧ Real.exp (-γ n*(f n).a.i.length)*(ν₀).real (A n) ≤
      (ν₀).real (E n)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Z n ⊆ A n ∧
      Real.exp (-e n*(f n).a.i.length)*(ν₀).real (A n) ≤ (ν₀).real (Z n) := by
  refine ⟨fun n => γ n + Real.log 2/(f n).a.i.length,
    by simpa using hg.add ((tendsto_const_nhds (x := Real.log 2)).div_atTop hl),?_⟩
  filter_upwards [ha] with n hn
  refine ⟨(h.inside n).trans hn.1,?_⟩
  rw [halved _ (f n).a.i.length_pos,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hn.2 (by norm_num)).trans (h.retained n)

end Removal
end Critical.Shield.Alarm.Selection
