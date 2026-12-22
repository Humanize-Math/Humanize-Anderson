import Critical.TransitCloudEarlier
import Critical.TransitPointPush

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudActiveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot
open scoped ContinuousMap

/-- On a supported vector, an update only needs the rate on the enlarged
support. A pointwise bound on that set controls the whole output. -/
theorem patch_update (s : Gauge W φ m B A) (l : ℕ) (Q : C(UnitTorus,ℝ))
    {R M : ℝ} {x : UnitTorus} {f : UnitTorusDomain} (hf : Screen.Supported f (testing R x))
    (hm : 0 ≤ M) (hq : ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → |Q y| ≤ M) :
    ‖s.update l Q (f:UnitTorusL2)‖ ≤ priceAt s l * M * ‖(f:UnitTorusL2)‖ := by
  let Q' : C(UnitTorus,ℝ) := ⟨fun y => max (-M) (min M (Q y)),
    continuous_const.max (continuous_const.min Q.continuous)⟩
  have he : s.update l (Q-Q') (f:UnitTorusL2) = 0 := by
    refine quiet_insert s l _ hf ?_
    intro y hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hq y hy)
    change Q y - max (-M) (min M (Q y)) = 0
    rw [min_eq_right h₂,max_eq_right h₁,sub_self]
  rw [map_sub,ContinuousLinearMap.sub_apply] at he
  rw [sub_eq_zero.mp he]
  refine ((s.update l Q').le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (update_norm s l Q' hm ?_) (norm_nonneg _))
  intro y
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hm]) (min_le_left _ _)⟩

namespace Room

variable (h : s.Room w) {i : ℕ} (z : ℕ → Ω) (v : Input)
    (D : ℕ → UnitTorusOperator) {x : UnitTorus} {R : ℝ}

def ActiveMajor (x : UnitTorus) (R : ℝ) (i j : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ l ∈ Finset.Ico i j, 0 ≤ M l ∧
    ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → h.mask l z y ≠ 0 →
      |h.maskRate l z v (D l) y| ≤ M l

def payment (s : Gauge W φ m B A) (i j : ℕ) (M : ℕ → ℝ) :=
  ∑ l ∈ Finset.Ico i j, priceAt s l * M l

theorem mask_patch {M : ℕ → ℝ} (hm : h.ActiveMajor z v D x R i j M)
    {f : UnitTorusDomain} (hf : Screen.Supported f (testing R x)) :
    ‖(∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (D l))) (f:UnitTorusL2)‖ ≤
      payment s i j M * ‖(f:UnitTorusL2)‖ := by
  rw [ContinuousLinearMap.sum_apply,payment,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  refine patch_update s l _ hf (hm l hl).1 ?_
  intro y hy
  by_cases ha : h.mask l z y = 0
  · rw [h.inactive_rate l z v (D l) y ha,abs_zero]
    exact (hm l hl).1
  exact (hm l hl).2 y hy ha

theorem patch_bound {M : ℕ → ℝ} (hm : h.ActiveMajor z v D x R i j M)
    {f : UnitTorusDomain} (hf : Screen.Supported f (testing R x)) {g : UnitTorusL2}
    {F E : ℝ} (hg : ‖g‖ ≤ F) (hr : ‖g-(f:UnitTorusL2)‖ ≤ E)
    {T : UnitTorusOperator} (ht : T = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (D l))) :
    ‖T g‖ ≤ ‖T‖*E + payment s i j M * (F+E) := by
  have ha : 0 ≤ payment s i j M := Finset.sum_nonneg fun l hl => mul_nonneg
    (div_nonneg q.setup.nonneg (s.grid.pos _).le) (hm l hl).1
  have he : ‖(f:UnitTorusL2)‖ ≤ F+E := by
    have he := (norm_sub_le g (g-(f:UnitTorusL2))).trans (add_le_add hg hr)
    rwa [sub_sub_cancel] at he
  have heq : T g = T (g-(f:UnitTorusL2)) + T (f:UnitTorusL2) := by
    rw [map_sub,sub_add_cancel]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))) ?_)
  rw [ht]
  exact (h.mask_patch z v D hm hf).trans (mul_le_mul_of_nonneg_left he ha)

end Room

end Gauge
end Critical.Shield.Method.Vary
