import PaperAlignment.FormUnitRatio

/-! Enlarge the observation ball to contain all scaled cells. The fixed factor costs a constant in the logarithmic estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance squareSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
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

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

open OffBall.Source.Rows

def twice (u : ℕ) := 2*u+1

omit ζ₀ in
theorem double_charge {D : ℝ} (hD : 0 ≤ D) (d u : ℕ) :
    Rows.growth D d (twice u) ≤ Rows.growth (D*2^5) d u := by
  let r : ℝ := 2+((u : ℝ)+1)
  have he : 2+((twice u:ℝ)+1) ≤ r^2 := by
    unfold r twice
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) u]
  have hx := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hx
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2+((twice u:ℝ)+1) by
    linarith [Nat.cast_nonneg (α := ℝ) (twice u)])
  unfold Rows.growth
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hD
  apply pow_le_pow_left₀ (by positivity)
  change _ ≤ 2 * (1+(d:ℝ)+Real.log r)
  push_cast at hx
  linarith only [hx,Nat.cast_nonneg (α := ℝ) d]

omit ζ₀ in
theorem double_cover (w : Visit (supply P) (CourseRange W φ m L B))
    (d u : ℕ) (s : Ratio) (n : ℕ) (i : Fin (Rows.grid w d).n)
    (hi : dist w.site.z ((Rows.grid w d).center i) ≤
      ((u:ℝ)+1)*(s.r n*w.radius)+Rows.width w d) :
    i ∈ Rows.inBall w d (twice u+1) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans (add_le_add_right ?_ _)⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ w.radius_pos.le
  unfold twice
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (s.each n).2 (by positivity : 0 ≤ (u:ℝ)+1)]

theorem SourceLimits.cell_limits (l : SourceLimits b a z) {ι : ℕ → ℕ} (hi : StrictMono ι) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d u : ℕ,
    (∀ i, Tendsto (fun n => Rows.row (b.records (a.ξ (ι n))) ζ₀.pos
      (restore W (z (a.ξ (ι n)))) d (twice u) i) atTop (𝓝 (a.cells d (twice u) i))) ∧
    Tendsto (fun n => Rows.energy (b.records (a.ξ (ι n))) ζ₀.pos d (twice u+1)
      (restore W (z (a.ξ (ι n))))) atTop (𝓝 (∑ i, a.cells d (twice u) i ^ 2)) ∧
    ∑ i, a.cells d (twice u) i ^ 2 ≤ Rows.growth D d u := by
  obtain ⟨D,hD,hh⟩ := l.bound
  exact ⟨D*2^5,by positivity,fun d u =>
    ⟨fun i => (l.peaks d (twice u) i).comp hi.tendsto_atTop,
    (l.squares d (twice u)).comp hi.tendsto_atTop,
    (hh d (twice u)).trans (double_charge hD d u)⟩⟩

end Critical.Shield.Alarm.Selection
