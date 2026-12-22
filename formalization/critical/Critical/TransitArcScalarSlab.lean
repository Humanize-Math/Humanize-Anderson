import Critical.TransitArcScalarHeat

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance scalarWeightOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}


def slab (L : Coordinates.Kinetic) (t A B x y : ℝ) (k : I) :=
  ∫ u in Ioc x y, weighted L t A B u k

def edgeMoment (A B x y : ℝ) :=
  A*((y:ℝ)^(-1:ℤ)-x^(-1:ℤ))/(-1) + B*(y^(-2:ℤ)-x^(-2:ℤ))/(-2)

private theorem compare_power (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) {n : ℤ} (hn : n+1 ≠ 0) :
    IntegrableOn (fun u => u^n) (Ioc x y) ∧
    (∫ u in Ioc x y, u^n) = (y^(n+1)-x^(n+1))/((n+1:ℤ):ℝ) := by
  have hh : ContinuousOn (fun u => u^n) (Icc x y) := by
    intro z hz
    have := ((zero_lt_one.trans_le hx).trans_le hz.1).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact Or.inl this)
  have he : (0:ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]
    exact fun h => not_le.mpr (zero_lt_one.trans_le hx) h.1
  refine ⟨(hh.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le hxy,integral_zpow (Or.inr ⟨by omega,he⟩)]
  push_cast
  ring

theorem slab_rate (L : Coordinates.Kinetic) (A B : ℝ) (ht : 0 < t) (hu : t ≤ 1/12)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    Summable (slab L t A B x y) ∧
    |(∑' k, slab L t A B x y k) - trMark L*continuum*edgeMoment A B x y| ≤
      (3*|A|+|B|)*(4*spreadCost*Real.sqrt t*‖L‖)*(y-x) := by
  have h := weighted_block L A B ht hx hy
  obtain ⟨h₂,he₂⟩ := compare_power x y hx hxy (n:=-2) (by decide)
  obtain ⟨h₃,he₃⟩ := compare_power x y hx hxy (n:=-3) (by decide)
  have h₄ := (h₂.const_mul A).add (h₃.const_mul B)
  have hi := close_integral hxy h.integrates (h₄.const_mul (trMark L*continuum))
    (fun u hh => weighted_rate L A B ht hu (hx.trans hh.1.le) (hh.2.trans hy))
  refine ⟨h.total.summable,?_⟩
  unfold slab
  rw [h.total.tsum_eq]
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (h₂.const_mul A) (h₃.const_mul B),
    integral_const_mul,integral_const_mul,he₂,he₃] at hi
  norm_num [edgeMoment] at hi ⊢
  simpa only [mul_div_assoc] using hi

end Critical.LinearFlow.Meter.Trace
