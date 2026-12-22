import Critical.FastThetaAngular
import Critical.AlarmMassEdgesLimit

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaBlockOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

/-- A family with a common summable majorant on a closed interval. -/
structure Block (x y : ℝ) (F : ℝ → I → ℝ) : Prop where
  cont : ∀ k, Continuous (fun t => F t k)
  major : ∃ U : I → ℝ, Summable U ∧ ∀ k t, t ∈ Icc x y → ‖F t k‖ ≤ U k

variable {F G : ℝ → I → ℝ}

theorem close_integral (ho : x ≤ y) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc x y)) (hg : IntegrableOn g (Ioc x y))
    (h : ∀ t ∈ Ioc x y, |f t - g t| ≤ B) :
    |(∫ u in Ioc x y, f u) - ∫ u in Ioc x y, g u| ≤ B*(y-x) := by
  rw [←integral_sub hf hg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using h t ht
  simp [measureReal_def,Real.volume_Ioc,ho,mul_comm]

namespace Block
variable (h : Block x y F)
include h

theorem has (ht : t ∈ Icc x y) : Summable (F t) := by
  obtain ⟨U,hu,hx⟩ := h.major
  exact Summable.of_norm_bounded U hu fun k => hx k t ht

theorem integrates :
    IntegrableOn (fun u => ∑' k, F u k) (Ioc x y) := by
  obtain ⟨U,hu,hx⟩ := h.major
  have hh : ContinuousOn (fun t => ∑' k, F t k) (Icc x y) :=
    continuousOn_tsum (f := fun k t => F t k) (fun k => (h.cont k).continuousOn) hu hx
  exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem total :
    HasSum (fun k => ∫ t in Ioc x y, F t k) (∫ t in Ioc x y, ∑' k, F t k) := by
  obtain ⟨U,hu,hx⟩ := h.major
  refine hasSum_integral_of_dominated_convergence (F := fun k t => F t k)
    (fun k _ => U k) (fun k => (h.cont k).aestronglyMeasurable)
    ?_ (.of_forall fun _ => hu) (integrable_const _) ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hx k t (Ioc_subset_Icc_self ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (h.has (Ioc_subset_Icc_self ht)).hasSum

theorem plus (hG : Block x y G) : Block x y (fun u k => F u k + G u k) := by
  obtain ⟨U,hu,hx⟩ := h.major
  obtain ⟨V,hv,hy⟩ := hG.major
  exact ⟨fun k => (h.cont k).add (hG.cont k),U+V,hu.add hv,fun k t ht =>
    (norm_add_le _ _).trans (add_le_add (hx k t ht) (hy k t ht))⟩

theorem times (C : ℝ) : Block x y (fun u k => C*F u k) := by
  obtain ⟨U,hu,hx⟩ := h.major
  refine ⟨fun k => continuous_const.mul (h.cont k),_,hu.mul_left ‖C‖,fun k t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx k t ht) (norm_nonneg C)

end Block

end Critical.LinearFlow.Meter.Trace
