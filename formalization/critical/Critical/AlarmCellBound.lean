import Critical.AlarmSplice
import Critical.SeedVolume

/-! The cell bounds only require a uniform on-diagonal estimate, a
long-distance cutoff, and stability in the tape near the left endpoint.
No regularity of the right-hand test at mesh scale is required. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Seed Method
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

private abbrev ν : Measure UnitTorus := volume

variable {j : ℕ} {U : Tape j → UnitTorusOperator} {t : ℝ} {ht : 0 < t}
  {ρ M E F R : ℝ}

structure CellsAt (U : Tape j → UnitTorusOperator) (ht : 0 < t)
    (ρ M E F R : ℝ) : Prop where
  measured : ∀ f, Measurable (fun z => U z f)
  size : 0 ≤ M
  small : 0 ≤ E
  far : 0 ≤ F
  uniform : ∀ u p, ‖physicalHeatSmoothedKernel ht (U u) p‖ ≤ M
  exterior : ∀ u (x y : UnitTorus), F ≤ dist x y →
    ‖physicalHeatSmoothedKernel ht (U u) (x,y)‖ ≤ E
  interior : ∀ z (u v : Tape j),
    (∀ l, ∀ x ∈ Metric.closedBall z R, (u l x).re = (v l x).re) →
    ∀ x ∈ Metric.closedBall z (ρ/2), ∀ y : UnitTorus,
      ‖physicalHeatSmoothedKernel ht (U u) (x,y) -
        physicalHeatSmoothedKernel ht (U v) (x,y)‖ ≤ E

namespace CellsAt
variable (h : CellsAt U ht ρ M E F R) {ψ : C(UnitTorus × UnitTorus,ℝ)}

private theorem integrable_pair (ht : 0 < t) (V : UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus,ℝ)) :
    Integrable (fun p => ψ p * (physicalHeatSmoothedKernel ht V p).re) (ν.prod ν) :=
  (ψ.continuous.mul (Complex.continuous_re.comp
    (continuous_physicalHeatSmoothedKernel ht V))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

include h

theorem difference (a : PhysicalCoarseCell ρ ψ) (u v : Tape j)
    (huv : ∀ l, ∀ x ∈ Metric.closedBall a.centre R, (u l x).re = (v l x).re) :
    |physicalFullKernelCellPairing ht U ψ a.source u -
      physicalFullKernelCellPairing ht U ψ a.source v| ≤ a.weight*E := by
  rw [physicalFullKernelCellPairing, physicalFullKernelCellPairing,
    ← integral_sub (integrable_pair ht (U u) ψ).integrableOn
      (integrable_pair ht (U v) ψ).integrableOn, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := a.weight*E) (measure_lt_top _ _) ?_).trans
    (mul_le_of_le_one_right (mul_nonneg a.weight_nonneg h.small) ((measureReal_mono
        (Set.subset_univ _)).trans (by simp)))
  intro p hp
  rw [← mul_sub,← Complex.sub_re,norm_mul]
  exact mul_le_mul (a.norm_test_le _ hp.1) ((Complex.abs_re_le_norm _).trans
    (h.interior a.centre u v huv p.1 (a.subset_ball hp.1) p.2)) (norm_nonneg _) a.weight_nonneg

theorem amplitude (hρ : 0 < ρ) (a : PhysicalCoarseCell ρ ψ) (u : Tape j) :
    |physicalFullKernelCellPairing ht U ψ a.source u| ≤
      a.weight * (M*(2*ρ)^4*(2*(F+ρ))^4 + E) := by
  let A := Metric.ball a.centre (F+ρ)
  have hc : 0 < F+ρ := add_pos_of_nonneg_of_pos h.far hρ
  have ha : MeasurableSet A := measurableSet_ball
  let T := a.source ×ˢ A
  let S := a.source ×ˢ Aᶜ
  have hTS : Disjoint T S :=
    Set.disjoint_left.mpr fun _ hp hq => hq.2 hp.2
  have he : T ∪ S = a.source ×ˢ univ := by
    ext p
    simp only [T,S,mem_union,mem_prod,mem_univ,and_true,mem_compl_iff]
    tauto
  have hm : (ν.prod ν).real T ≤ (2*ρ)^4*(2*(F+ρ))^4 := by
    unfold T
    rw [Measure.real,Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_le_mul ((measureReal_mono (a.subset_ball.trans
      (Metric.closedBall_subset_ball (half_lt_self hρ)))).trans (ball_upper _ hρ))
      (ball_upper _ hc) ENNReal.toReal_nonneg (by positivity)
  have hi := integrable_pair ht (U u) ψ
  rw [physicalFullKernelCellPairing,← he,setIntegral_union hTS
    (a.measurable_source.prod ha.compl) hi.integrableOn hi.integrableOn,
    ← Real.norm_eq_abs,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_setIntegral_le_of_norm_le_const (C := a.weight*M)
      (measure_lt_top _ _) ?_).trans ?_
    · intro p hp
      rw [norm_mul]
      exact mul_le_mul (a.norm_test_le _ hp.1)
        ((Complex.abs_re_le_norm _).trans (h.uniform u p)) (norm_nonneg _) a.weight_nonneg
    · exact (mul_le_mul_of_nonneg_left hm (mul_nonneg a.weight_nonneg h.size)).trans_eq (by ring)
  · refine (norm_setIntegral_le_of_norm_le_const (C := a.weight*E) (measure_lt_top _ _) ?_).trans
      (mul_le_of_le_one_right (mul_nonneg a.weight_nonneg h.small) ((measureReal_mono
        (Set.subset_univ _)).trans (by simp)))
    intro p hp
    have hu := Metric.mem_closedBall.mp (a.subset_ball hp.1)
    have hv : F+ρ ≤ dist p.2 a.centre := not_lt.mp hp.2
    have hd : F ≤ dist p.1 p.2 := by
      linarith only [hρ,hu,hv,dist_triangle p.2 p.1 a.centre,dist_comm p.1 p.2]
    rw [norm_mul]
    exact mul_le_mul (a.norm_test_le _ hp.1)
      ((Complex.abs_re_le_norm _).trans (h.exterior u p.1 p.2 hd))
      (norm_nonneg _) a.weight_nonneg

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {D L C : ℝ} {V : Space Ω → UnitTorusOperator}

def patches (h : CellsAt U ht ρ M E F R) (hj : j < r.k) (hρ : 0 < ρ) (hd : R+ρ+m.padding φ i r j ≤ D)
    (ψ : C(UnitTorus × UnitTorus,ℝ)) (he : ∀ z, V z = U (m.data W φ i r j z))
    (hC : 0 ≤ C)
    (ha : M*(2*ρ)^4*(2*(F+ρ))^4 + E ≤ C*ρ^2*L^4)
    (hb : E ≤ C*ρ^2*L^(-60:ℝ)) :
    Patches (supply P) V ht ψ ρ D (C*ρ^2*L^4) (C*ρ^2*L^(-60:ℝ)) :=
  tapePatches W φ i m r hj hρ hd ψ U h.measured he (by positivity) (h.small.trans hb)
    (fun a z => (h.amplitude hρ a z).trans (mul_le_mul_of_nonneg_left ha a.weight_nonneg))
    (fun a u v huv => (h.difference a u v huv).trans
      (mul_le_mul_of_nonneg_left hb a.weight_nonneg))

end CellsAt
end Critical.Shield.Alarm
