import Critical.JointGraph
import Critical.JointInput

/-! A spatial fourth moment bound on a high probability event is
enough. The exceptional set need not be fixed as the mass varies.
The exceptional exponent is independent of the number of layers. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

namespace Shield.Method.Graph

theorem absorb {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {N S K a : ℝ} (f : Z → UnitTorusDomain) (hm : Measurable (fun z => (f z).val))
    (hn : 1 ≤ N) (hs : 1 ≤ S) (ha : 0 ≤ a)
    (h : ∀ z, fourth (f z).val ≤ K^4*Real.exp (78*N))
    (he : μ.real {z | (K^2*S^a)^2/2 < fourth (f z).val} ≤ Real.exp (-80*N)) :
    TerminalFourth μ (fun z => (f z).val) (K^2*S^a) := by
  let D := K^4*Real.exp (78*N)
  let H := (K^2*S^a)^2/2
  let E := {z | H < fourth (f z).val}
  have hd : 0 ≤ D := by unfold D; positivity
  have hp : 0 ≤ H := by unfold H; positivity
  have h₀ : Measurable (fun z => fourth (f z).val) := fourth_measurable.comp hm
  have hE : MeasurableSet E := measurableSet_lt measurable_const h₀
  have hi : Integrable (fun z => fourth (f z).val) μ := by
    refine (integrable_const D).mono' h₀.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ fourth (f z).val from integral_nonneg
      fun _ => by positivity)]
    exact h z
  refine ⟨.of_forall fun z => (domain_fourth (f z)).1,hi,?_⟩
  have hj := (integrable_const (μ := μ) D).indicator hE
  refine (integral_mono hi ((integrable_const H).add hj) (fun z => ?_)).trans ?_
  · rw [Pi.add_apply]
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact (h z).trans (le_add_of_nonneg_left hp)
    rw [Set.indicator_of_not_mem hz,add_zero]
    exact le_of_not_gt hz
  rw [integral_add' (integrable_const _) hj,integral_const,measureReal_univ_eq_one,
    one_smul,integral_indicator_const _ hE,smul_eq_mul]
  have hh : Real.exp (-80*N)*D ≤ K^4/2 := by
    rw [show Real.exp (-80*N)*D = Real.exp (-(2*N))*K^4 by
      unfold D
      rw [mul_left_comm,← Real.exp_add,show -80*N+78*N = -(2*N) by ring,mul_comm]]
    have h₁ : Real.exp (-(2*N)) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [hn,Real.add_one_le_exp (2*N)]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ K^4)).trans_eq (by ring)
  have h₂ : K^4 ≤ (K^2*S^a)^2 := by
    rw [mul_pow,← pow_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_rpow hs ha))
  unfold H
  linarith only [(mul_le_mul_of_nonneg_right he hd).trans hh,h₂]

end Shield.Method.Graph

namespace Trajectory.Chart
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)

theorem terminal_of_exception (hb : 0 < B) :
    ∀ᶠ j in atTop, ∀ {N : ℝ} (p : Record.Point N q.L),
      scale j ≤ N → N ≤ 2*scale j → matrixCube p.G ((10*s.δ)/256) →
      ∀ (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
        (hn : 0 < (⌊p.i.length⌋₊:ℝ))
        (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))
        (c S a : ℝ), 1 ≤ S → 0 ≤ a →
        (supply P).real {z | ((d.s.data j).K^2*S^a)^2/2 < fourth (h.u c z)} ≤
          Real.exp (-80*scale j) →
        TerminalFourth (supply P) (h.u c) ((d.s.data j).K^2*S^a) := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop ((5*s.δ)⁻¹)),
    scale_tendsto.eventually (eventually_ge_atTop (180000*12^4)),
    scale_tendsto.eventually (Seed.micro_cost (add_nonneg q.hL zero_le_one) hb
      s.setup.bound)] with j h₁ h₂ h₃ h₄ hv
  intro N p hlo hhi near hr hn h c S a hS ha he
  have hp : Seed.Principal p.kinetic := by
    apply Seed.recorded_principal
    intro x y
    exact (near x y).trans (by linarith only [s.small])
  have hL := hlo.trans p.size.length.ge
  have hE : scale j ≤ Real.exp (6*scale j) := by
    linarith only [Real.add_one_le_exp (6*scale j),scale_pos j]
  exact Graph.absorb (h.point c) (h.measurable_u c) (by linarith only [h₄]) hS ha
    (q.graph_fourth φ W d B s m mesh p j hr hn h hb (hd _ h₂ p.i hL) hp
      (ht _ h₁ p.i hL) near (h₃.trans hE) (h₄.trans hE)
      (hv p.i (p.size.length.le.trans hhi)) c) he

end Trajectory.Chart
end Critical
