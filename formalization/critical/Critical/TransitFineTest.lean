import Critical.TransitFineSlabs
import Critical.TransitSparseSensors

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot.Sparse Tangent.Even Slice
open scoped ENNReal

namespace Room

variable (h : s.Room w) {a b : ℕ} (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The number of these measurements is bounded independently of the cutoff. -/
def Measured (a b : ℕ) (K : ℝ) : Prop :=
  ∀ r : ℕ, (r:ℝ) ≤ stations m K →
    let i := a + r*Slice.width m K A
    i < b → ∀ hi : i < s.grid.k, Bound ((ν₀).restrict (h.safe b)) 32
      (fun z => h.initialBill hi z v (fun j => V j z) K) (levelBudget β A v)

theorem measured_sensor {y : ℝ} (p : s.Shot y) (hp : Wall s K)
    (ha : 1600*Board.sensorCost q K/β ≤ A)
    (hu : ∀ᵐ z ∂((ν₀).restrict (h.safe (s.grid.firstFace y))),
      h.Follows z v (fun i => V i z) a (s.grid.firstFace y))
    (hm : h.Measured v V a (s.grid.firstFace y) K)
    {l : ℕ} (hl : l ∈ Finset.Ico a (s.grid.firstFace y)) :
    Sensor (y:=y) h v V l (markedAllowance β A v) := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hl
  obtain ⟨r,hr,hi,hb⟩ := finite_stations s K hl (hh.le.trans p.bound)
  let i := a+r*Slice.width m K A
  have hj : l < s.grid.k := hh.trans_le p.bound
  have hi' : i < s.grid.k := hi.trans_lt hj
  let D := (1+Board.sensorCost q K)*((multiplier m K)^(l-i))
  have hd : 0 ≤ D := by
    have hc := Board.sensorCost_nn q K
    have h₀ : 0 ≤ multiplier m K := le_trans (by norm_num) (multiplier_min m K)
    unfold D
    positivity
  let Y := fun z => D * h.initialBill hi' z v (fun j => V j z) K
  let μ := (ν₀).restrict (h.safe (s.grid.firstFace y))
  have hy : Bound μ 32 Y (markedAllowance β A v) := by
    refine ((hm r hr (hi.trans_lt hh) hi').scale D).mono ?_
    rw [Real.norm_of_nonneg hd]
    unfold D
    rw [mul_assoc]
    exact Slice.absorb m K v ha hb
  let F := hy.measured.mk Y
  have hf : Y =ᵐ[μ] F := hy.measured.ae_eq_mk
  have hM : Measurable F := hy.measured.stronglyMeasurable_mk.measurable
  have hF : Bound μ 32 F (markedAllowance β A v) :=
    ⟨hy.pos,hM.aestronglyMeasurable,(eLpNorm_congr_ae hf.symm).trans_le hy.upper⟩
  refine ⟨hy.pos,fun z _ => ‖F z‖,hM.norm.comp measurable_fst,fun _ _ => norm_nonneg _,
    fun z => ⟨‖F z‖,fun _ => le_rfl⟩,fun _ => ?_,?_⟩
  · simpa only [Nat.cast_ofNat] using hF.norm.upper
  filter_upwards [hu,hf] with z hz hz' t _ u _
  rw [← hz']
  rw [Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  unfold Y D
  rw [mul_assoc]
  refine h.sensor_bill hi' z v (fun j => V j z) hj hp hi ?_ u
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
  exact hz j (Finset.mem_Ico.mpr ⟨(Nat.le_add_right _ _).trans h₁,h₂.trans hh⟩)

end Room

end Gauge
end Critical.Shield.Method.Vary
