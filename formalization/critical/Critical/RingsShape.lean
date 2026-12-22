import Critical.CollarLayouts
import Critical.DecaySupportFlow

/-! Compactly supported cutoffs for the mass of a solution in a ball.
The kinetic IMS error is charged only on the annulus. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsShapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}


def mass (z : UnitTorus) (s : ℝ) (u : UnitTorusL2) :=
  ∫ x in Metric.closedBall z s, ‖u x‖^2 ∂ν₀

theorem square_int (u : UnitTorusL2) : Integrable (fun x => ‖u x‖^2) ν₀ :=
  (Lp.memLp u).integrable_norm_pow (p:=2) (by decide)

theorem mass_nn (z : UnitTorus) (s : ℝ) (u : UnitTorusL2) : 0 ≤ mass z s u :=
  integral_nonneg fun _ => sq_nonneg _

theorem monotone (u : UnitTorusL2) (h : r ≤ s) : mass z r u ≤ mass z s u :=
  setIntegral_mono_set (square_int u).integrableOn (.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (fun _ hx => Metric.closedBall_subset_closedBall h hx))

structure Gate (z : UnitTorus) (s B : ℝ) where
  q : UnitTorus → ℝ
  k : ℝ
  p : Shape k
  b : Shape k
  pos : 0 ≤ k
  scale : k*s ≤ B
  lip : ∃ w > 0, ∀ x y, |q x-q y| ≤ (1/w)*dist x y
  switch : Collar.Switch p q
  band : Band b q
  inside : ∀ x, dist x z ≤ s → p.θ x = 1 ∧ b.θ x = 0
  outside : ∀ x, 128*s < dist x z → p.θ x = 0 ∧ b.θ x = 0

theorem gates : ∃ B : ℝ, 0 < B ∧ ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 →
    Nonempty (Gate z s B) := by
  obtain ⟨B,hB,h⟩ := Profile.layouts
  refine ⟨B,hB,?_⟩
  intro z s hs hu
  let w := 9*s/B
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨hl,k,hk,hk',⟨d⟩⟩ := h hw (by unfold w; rw [mul_div_cancel₀ _ hB.ne'] : B*w ≤ 9*s) z
  let q := Profile.radius z (9*s)
  have he (x : UnitTorus) (hx : q x < 3) : d.η.θ x = 1 := by
    have hh := d.split x
    rw [d.switch.1 _ hx] at hh
    nlinarith only [hh,(d.η.interval x).1]
  have hf (x : UnitTorus) (hx : 4 < q x) : d.η.θ x = 0 := by
    have hh := d.split x
    rw [d.switch.2 _ hx] at hh
    nlinarith only [hh]
  refine ⟨⟨fun x => 7-q x,k,d.η,d.θ,hk,?_,⟨w,hw,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩⟩
  · unfold w at hk'
    rw [← mul_div_assoc,div_le_iff₀ hB] at hk'
    linarith only [hk',hB]
  · intro x y
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hl x y
  · intro x hx
    change 7-q x < 3 at hx
    exact hf _ (by linarith only [hx])
  · intro x hx
    change 4 < 7-q x at hx
    exact he _ (by linarith only [hx])
  · intro x hx hy
    change 2 ≤ 7-q x at hx
    change 7-q x ≤ 5 at hy
    exact d.band _ (by change 2 ≤ q x; linarith only [hy]) (by change q x ≤ 5; linarith only [hx])
  · intro x hx
    have hh : q x < 1 := Profile.near z (by positivity) hu x (by
      linarith only [mul_lt_mul_of_pos_right (lt_of_le_of_lt Real.pi_le_four (by norm_num : (4:ℝ) < 9/2)) hs,
        mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
    exact ⟨he _ (by linarith only [hh]),d.inner _ hh⟩
  intro x hx
  have hh : 8 < q x := lt_of_not_ge fun h' => by
    linarith only [Profile.far_bound z (by positivity) hu x h',hx,hs]
  exact ⟨hf _ (by linarith only [hh]),d.outer _ (by change 6 < q x; linarith only [hh])⟩

namespace Gate
variable (d : Gate z s B) (u : UnitTorusDomain)

theorem lower : mass z s u ≤ ‖(d.p.cut u : UnitTorusL2)‖^2 := by
  rw [mass,← complexL2_integral_norm_sq,← integral_indicator measurableSet_closedBall]
  refine integral_mono_ae ((square_int _).indicator measurableSet_closedBall) (square_int _) ?_
  filter_upwards [d.p.ae u] with x hx
  by_cases h : x ∈ Metric.closedBall z s
  · rw [indicator_of_mem h,hx,(d.inside x (Metric.mem_closedBall.mp h)).1,
      Complex.ofReal_one,one_mul]
  rw [indicator_of_not_mem h]
  exact sq_nonneg _

theorem upper : ‖(d.p.cut u : UnitTorusL2)‖^2 ≤ mass z (128*s) u := by
  rw [mass,← complexL2_integral_norm_sq,← integral_indicator measurableSet_closedBall]
  refine integral_mono_ae (square_int _) ((square_int _).indicator measurableSet_closedBall) ?_
  filter_upwards [d.p.ae u] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (d.p.interval x).1]
  by_cases h : x ∈ Metric.closedBall z (128*s)
  · rw [indicator_of_mem h]
    exact pow_le_pow_left₀ (mul_nonneg (d.p.interval x).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (d.p.interval x).2) 2
  rw [indicator_of_not_mem h,(d.outside x (lt_of_not_ge (mt Metric.mem_closedBall.mpr h))).1,
    zero_mul]
  norm_num

theorem annulus (hs : 0 < s) : ‖(d.b.cut u : UnitTorusL2)‖^2 ≤
    mass z (128*s) u - mass z s u := by
  rw [mass,mass,← complexL2_integral_norm_sq,← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall,
    ← integral_sub ((square_int _).indicator measurableSet_closedBall)
      ((square_int _).indicator measurableSet_closedBall)]
  refine integral_mono_ae (square_int _)
    (((square_int _).indicator measurableSet_closedBall).sub
      ((square_int _).indicator measurableSet_closedBall)) ?_
  filter_upwards [d.b.ae u] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (d.b.interval x).1]
  by_cases h : x ∈ Metric.closedBall z s
  · have hh : x ∈ Metric.closedBall z (128*s) :=
      Metric.closedBall_subset_closedBall (by linarith only [hs]) h
    rw [indicator_of_mem h,indicator_of_mem hh,(d.inside x (Metric.mem_closedBall.mp h)).2]
    norm_num
  rw [indicator_of_not_mem h,sub_zero]
  by_cases hh : x ∈ Metric.closedBall z (128*s)
  · rw [indicator_of_mem hh]
    exact pow_le_pow_left₀ (mul_nonneg (d.b.interval x).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (d.b.interval x).2) 2
  rw [indicator_of_not_mem hh,(d.outside x (lt_of_not_ge (mt Metric.mem_closedBall.mpr hh))).2,
    zero_mul]
  norm_num

end Gate
end Critical.Shield.Rings

