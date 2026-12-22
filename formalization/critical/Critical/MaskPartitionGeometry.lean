import Critical.MaskPartition
import Critical.GapBoxes

/-! Geometry of concentric screening patches. A finite square partition
works for every bounded measurable kernel with a common second moment
bound in the two spatial variables. -/
noncomputable section
namespace Critical.Shield
open FixedMass PAM4D MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

structure Moments (D : ℝ) where
  N : UnitTorus × UnitTorus → ℂ
  B : ℝ
  bound_nonneg : 0 ≤ B
  measurable : Measurable N
  bounded : ∀ z, ‖N z‖ ≤ B
  row : ∀ᵐ x ∂(volume : Measure UnitTorus),
    (∫ y, ‖N (x,y)‖ * dist x y ^ 2 ∂(volume : Measure UnitTorus)) ≤ D
  column : ∀ᵐ y ∂(volume : Measure UnitTorus),
    (∫ x, ‖N (x,y)‖ * dist x y ^ 2 ∂(volume : Measure UnitTorus)) ≤ D

def Moments.operator {D : ℝ} (d : Moments D) : UnitTorusOperator :=
  boundedIntegralKernelOperator d.measurable d.bound_nonneg d.bounded

def testing (w : ℝ) (y : UnitTorus) : Set UnitTorus := Metric.closedBall y w

namespace Partition
variable {w C D t : ℝ} (p : Partition w C)

def kernel (d : Moments D) : Screen.KernelIMS p.θ (C/w^2) D where
  N := d.N
  ρ := fun z => dist z.1 z.2
  B := d.B
  R := Metric.diam (Set.univ : Set UnitTorus)
  bound_nonneg := d.bound_nonneg
  measurable := d.measurable
  bounded := d.bounded
  distance := (continuous_fst.dist continuous_snd).measurable
  diameter := fun z => by
    rw [abs_of_nonneg dist_nonneg]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  cutoff := p.cutoff
  square := p.square
  nonnegative := div_nonneg p.nonneg (sq_nonneg _)
  differences := p.differences
  row := d.row
  column := d.column

theorem kernel_operator (d : Moments D) : (p.kernel d).operator = d.operator := rfl

def core (j : Fin p.n) : Set UnitTorus := Metric.closedBall (p.center j) (w/8)
def enlarged (j : Fin p.n) : Set UnitTorus := Metric.closedBall (p.center j) (w/4)
def centers (j : Fin p.n) : Set UnitTorus := Metric.closedBall (p.center j) (w/2)

theorem on_core (j : Fin p.n) (x : UnitTorus) (hx : x ∉ p.core j) : p.θ j x = 0 := by
  have hz : p.χ j x = 0 := by
    by_contra h
    exact hx (p.supp j (subset_closure (show x ∈ Function.support (p.χ j : UnitTorus → ℂ)
      from h)))
  rw [θ,hz,Complex.zero_re]

theorem core_meas (j : Fin p.n) : MeasurableSet (p.core j) :=
  Metric.isClosed_closedBall.measurableSet

theorem enlarged_meas (j : Fin p.n) : MeasurableSet (p.enlarged j) :=
  Metric.isClosed_closedBall.measurableSet

theorem separation (h : 4*Real.sqrt t ≤ w) (j : Fin p.n) :
    ∀ x ∉ p.enlarged j, ∀ y ∈ p.core j, Real.sqrt t/10 ≤ dist x y := by
  intro x hx y hy
  have hx' := lt_of_not_ge (fun hh => hx (Metric.mem_closedBall.mpr hh))
  have hy' := Metric.mem_closedBall.mp hy
  linarith only [hx',hy',dist_triangle x y (p.center j),h,Real.sqrt_nonneg t]

theorem inside (hw : 0 ≤ w) (j : Fin p.n) :
    ∀ y ∈ p.centers j, p.core j ⊆ testing w y := by
  intro y hy z hz
  have hy' := Metric.mem_closedBall.mp hy
  have hz' := Metric.mem_closedBall.mp hz
  apply Metric.mem_closedBall.mpr
  rw [dist_comm y] at hy'
  linarith only [hy',hz',dist_triangle z (p.center j) y,hw]

theorem radius (h : 4*Real.sqrt t ≤ w) {ρ : UnitTorus × UnitTorus → ℝ}
    (hρ : ∀ x y, Real.sqrt t < dist x y → ρ (x,y) = 0) (j : Fin p.n) :
    ∀ x ∈ p.enlarged j, ∀ y ∉ p.centers j, ρ (x,y) = 0 := by
  intro x hx y hy
  have hx' := Metric.mem_closedBall.mp hx
  have hy' := lt_of_not_ge (fun hh => hy (Metric.mem_closedBall.mpr hh))
  apply hρ
  rw [dist_comm x y]
  linarith only [hx',hy',dist_triangle y x (p.center j),h]

end Partition

/-- Choose one width multiplier for all radii once the kinetic and
nonlocal error coefficients are known. -/
theorem width {δ C D : ℝ} (hd : 0 < δ) (hc : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ B : ℝ, 4 ≤ B ∧ ∀ {t w : ℝ}, 0 < t → B * Real.sqrt t ≤ w →
      6*(C/w^2)+(C/w^2)*D/2 ≤ δ/t := by
  let a := (6+D/2)*C/δ
  let B := Real.sqrt a + 4
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 4 ≤ B := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hp : 0 < B := by linarith only [hb]
  have hsq : (6+D/2)*C ≤ B^2*δ := by
    apply (div_le_iff₀ hd).mp
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg a)
      (show Real.sqrt a ≤ B by unfold B; linarith) 2
    rwa [Real.sq_sqrt ha] at hh
  refine ⟨B,hb,?_⟩
  intro t w ht hw
  have hw' := mul_pos hp (Real.sqrt_pos.mpr ht)
  have hh := pow_le_pow_left₀ hw'.le hw 2
  rw [mul_pow,Real.sq_sqrt ht.le] at hh
  rw [show 6*(C/w^2)+(C/w^2)*D/2 = ((6+D/2)*C)/w^2 by ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos (hw'.trans_le hw)) ht).mpr
  calc
    _ ≤ (B^2*δ)*t := mul_le_mul_of_nonneg_right hsq ht.le
    _ = δ*(B^2*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hd.le

end Critical.Shield

