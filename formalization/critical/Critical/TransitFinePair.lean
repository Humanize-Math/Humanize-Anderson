import Critical.TransitFineLegs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFinePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => fineTime_pos s x
open Tangent.Even
open scoped ENNReal

/-- A single test of the sandwich at the earlier endpoint. The heat time
is fixed independently of the layer, the later observation and the cell. -/
def FineEntries (s : Gauge W φ m B A) (w : Input) (h : s.Room w)
    (x : ℝ) (T : (ℕ → Ω) → UnitTorusOperator) : Prop :=
  ∀ u, eLpNorm (fun z => physicalHeatSmoothedKernel (fineTime_pos s x) (T z) u)
    ((2*16:ℕ):ℝ≥0∞) ((ν₀).restrict (h.safe (s.grid.firstFace x))) ≤
      ENNReal.ofReal (Real.exp (-A/6)/4)

include s in
theorem fine_clear {c : ℝ} (hc : Clearance A 0 c) (v : Input) :
    ceiling A^2*(Real.exp (-A/6)/4) +
      (leakage n₀*(2*ceiling A+leakage n₀) +
        4*Real.exp (-(n₀^2)/3200)*ceiling A*(ceiling A+leakage n₀))*Real.exp (c*A) ≤
      markedAllowance β A v/2 := by
  have ha : 1 ≤ allowance β A :=
    Real.one_le_exp_iff.mpr (by have := q.beta; have := s.pos; positivity)
  have he : Real.exp (-A/9) ≤ markedAllowance β A v :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_mul_of_one_le_left
      (add_nonneg (norm_nonneg _) (Real.exp_pos _).le) ha)
  have hh := hc (le_refl (Real.exp (-A/44)))
  simp only [zero_mul,zero_div,mul_zero,zero_add] at hh
  have hx : ceiling A^2*(Real.exp (-A/6)/4) = Real.exp (-A/9)/4 := by
    rw [ceiling,← mul_div_assoc,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    ring_nf
  rw [hx]
  linarith only [hh,he,Real.exp_pos (-A/9)]

variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

theorem fine_pair {c : ℝ} (ha : Threshold q 0 (5*A/4)) (ha' : 4000000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (hc : Clearance A 0 c)
    (hT : Bound ((ν₀).restrict (h.safe i₀)) 32
      (fun z => sandwich (b₀) z v.2.1 (V (i₀) z)) (Real.exp (c*A)))
    (hf : FineEntries s w h x (fun z => sandwich (b₀) z v.2.1 (V (i₀) z))) :
    ∀ l ∈ Finset.Ico (i₀) (j₀), ∀ i, Paired p r h v V l i := by
  have he : x ≤ y := by linarith only [s.pos,hx',hy]
  have hi : i₀ ≤ j₀ := p.face_le he
  have hF : FilteredCost ((ν₀).restrict (h.safe i₀)) (ht₀)
      (fun z => sandwich (b₀) z v.2.1 (V (i₀) z)) (Real.exp (c*A)) (Real.exp (-A/6)/4) :=
    ⟨hT,by positivity,hf⟩
  have hp := hF.restrict (Measure.restrict_mono (later_safe h hi) le_rfl)
  obtain ⟨g,hg⟩ := hp.flat (Real.exp_pos _).le (Real.exp_pos _).le (fine_clear (s:=s) hc v)
  have hb := later_base p r h he
  intro l hl i
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
  refine ⟨g,g,?_⟩
  filter_upwards [hg] with z hz
  intro _
  refine ⟨hz hb ?_,hz hb ?_⟩
  · intro u
    simp only [ContinuousLinearMap.mul_apply]
    exact fine_blur p r h ha ha' hx hy' hl hu
      (T:=sandwich (b₀) z v.2.1 (V (i₀) z))
      (U:=sandwich (b₀) z v.2.1 (V (i₀) z))
      (Or.inl rfl) (both_legs p r h ha ha' hx hx' hy hy' z u l).2
  intro u
  simp only [ContinuousLinearMap.mul_apply]
  exact fine_blur p r h ha ha' hx hy' hl hu
    (T:=sandwich (b₀) z v.2.1 (V (i₀) z))
    (U:=(sandwich (b₀) z v.2.1 (V (i₀) z)).adjoint)
    (Or.inr rfl) (both_legs p r h ha ha' hx hx' hy hy' z u l).1

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
