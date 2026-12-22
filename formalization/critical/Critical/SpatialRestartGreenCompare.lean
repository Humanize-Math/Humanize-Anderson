import Critical.SpatialRestartGreenPair
import Critical.TransitPointFactor
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenCompareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


private theorem scale {u v s t : ℝ} (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (hv : v^2 ≤ t^2) :
    s^3 * ((v/u)^2 * (L*u/t^2)^2) ≤ (s/t)^3 * L^2 * t := by
  calc
    _ = s^3 * (L^2 * v^2 / (t^2)^2) := by field_simp; ring
    _ ≤ s^3 * (L^2 * t^2 / (t^2)^2) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (sq_nonneg _)) (by positivity)
    _ = _ := by field_simp; ring

def heated (b : Contact Y β) (T : Op) (p : PT) (r κ : ℝ) :=
  b.S * amplitude (Shot.warm_pos b.positive) T p r (κ/2)

structure RoomLeg (a b : Contact Y β) (z : Y) (x : UnitTorus) (r κ L : ℝ) : Prop where
  actual : LocalLeg (Shot.warm_pos b.positive) (Reading.earlierColumn a b z x) x r κ (L*a.base/b.S^2)
  free : LocalLeg (Shot.warm_pos b.positive) (Reading.bridge a b (Reading.pulse a x)) x r κ (L*a.base/b.S^2)

structure Small (a b : Contact Y β) (z : Y) (x : UnitTorus) (r κ L P E : ℝ) : Prop where
  tested : pressure b z x r κ ≤ P
  raw : ‖Reading.inserted a b z x‖ ≤ L*a.base/b.S^2 * E
  field : (1+b.S*‖b.field z‖)*‖Reading.inserted a b z x‖ ≤ P*(L*a.base/b.S^2)

theorem compare {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hb : b.a = matrixHeat G hG) (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hS : b.S ≤ r^2) (hs : Spatial.Smooth r κ C)
    (he : a.b.ref.D = b.b.ref.D) (h : a.a = b.a) (hl : b.S ≤ a.S)
    (z : Y) (T : Op) (p : PT) {P E : ℝ} (hP : 0 ≤ P) (hE : E ≤ 1) (hE₀ : 0 ≤ E)
    (hp : ∀ x ∈ ({p.1,p.2} : Set UnitTorus), RoomLeg a b z x r κ L)
    (hq : ∀ x ∈ ({p.1,p.2} : Set UnitTorus), Small a b z x r κ L P E) :
    ‖Reading.drift a b z T p‖ ≤ (a.S/b.S)^3 * L^2 *
      (2*Real.sqrt (2*(4*a.S/b.S*(3*P)))*heated b T p r κ + 3*E*(b.S*‖T‖)) := by
  have ha := a.positive
  have hb' := b.positive
  have h₁ := hp p.1 (by simp)
  have h₂ := hp p.2 (by simp)
  have h₃ := hq p.1 (by simp)
  have h₄ := hq p.2 (by simp)
  have hd : κ/2 ≤ κ := (half_lt_self hk).le
  have hcorr := filtered (L:=L*a.base/b.S^2) hG hb hS hs he h hl z
  have hpair := change_pair T p hr hu (half_pos hk).le hE
    (weaker hr hu h₁.actual hd) (weaker hr hu h₂.actual hd) (weaker hr hu h₁.free hd)
    (hcorr _ hP h₁.actual h₁.free h₃.field h₃.tested)
    (hcorr _ hP h₂.actual h₂.free h₄.field h₄.tested) h₃.raw h₄.raw
  simp only [Reading.earlierColumn,add_sub_cancel_right] at hpair
  rw [Reading.slip_entry,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg ha.le _),Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair (sq_nonneg _))
    (pow_nonneg ha.le _)).trans ?_
  rw [← mul_assoc ((b.base/a.base)^2), ←mul_assoc (a.S^3)]
  have he' : 0 ≤ amplitude (Shot.warm_pos b.positive) T p r (κ/2) := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right
    (scale (L:=L) a.base_pos ha hb' (Shot.Tariff.right b)) (by positivity)).trans_eq ?_
  unfold heated
  ring

end Critical.Shield.Method.Vary.Gauge.Board.Green
