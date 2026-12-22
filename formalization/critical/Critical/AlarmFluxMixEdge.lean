import Critical.AlarmFluxMixRead

/-! Freezing one residual heat factor at the other endpoint costs
one ratio of radii. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixEdgeInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance AlarmFluxMixEdgeInstTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance AlarmFluxMixEdgeInstIsPr : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {H b w A r : ℝ}

theorem first_edge {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → ∀ p : UnitTorus,
      (∫ l, dist p l * Source.edge b w p l) ≤ C*w^5 := by
  obtain ⟨C,hC,h⟩ := edges (half_pos hb)
  refine ⟨2*C/b,by positivity,?_⟩
  intro w hw p
  have hg : Integrable (Source.edge (b/2) w p) :=
    (show Continuous (Source.edge (b/2) w p) by unfold Source.edge; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg dist_nonneg
    (Real.exp_pos _).le) (hg.const_mul (2*w/b)) (.of_forall ?_)).trans ?_
  · intro l
    let x := b/2*(dist p l/w)
    have he : dist p l ≤ (2*w/b)*Real.exp x :=
      (le_of_eq (by unfold x; field_simp; ring : dist p l = (2*w/b)*x)).trans
        (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one)
          (Real.add_one_le_exp _)) (by positivity))
    unfold Source.edge
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,show x + -b*(dist p l/w) = -(b/2)*(dist p l/w)
      by unfold x; ring]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h hw p) (by positivity : 0 ≤ 2*w/b)).trans_eq (by ring)

theorem row_change (hw : 0 < w) (hr : 0 < r) (ha : 0 ≤ A) (hh : 0 ≤ H)
    {C : ℝ} (p : UnitTorus)
    (hc : (∫ l, dist p l * Source.edge b w p l) ≤ C*w^5)
    (F : Test) (hf : ∀ l, |F (p,l)| ≤ H*w⁻¹^6*Source.edge b w p l)
    (g : UnitTorus → ℝ) (hg : Continuous g) (he : ∀ l, |g l-g p| ≤ A * (dist p l/r)) :
    ‖(∫ l, (↑(g l*w^2):ℂ) * (F (p,l):ℂ)) - (↑(g p*w^2):ℂ) * readRow p F‖ ≤
      A*H*C*(w/r) := by
  have hi (f : UnitTorus → ℝ) (hu : Continuous f) :
      Integrable (fun l => (↑(f l*w^2):ℂ) * (F (p,l):ℂ)) :=
    (show Continuous (fun l => (↑(f l*w^2):ℂ) * (F (p,l):ℂ)) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun l => dist p l * Source.edge b w p l) :=
    (show Continuous (fun l => dist p l * Source.edge b w p l)
      by unfold Source.edge; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let c := A*H*w⁻¹^4/r
  have hp : 0 ≤ c := by unfold c; positivity
  unfold readRow
  rw [← integral_const_mul,← integral_sub (hi g hg) (hi (fun _ => g p) continuous_const)]
  refine (norm_integral_le_of_norm_le (hj.const_mul c) (.of_forall ?_)).trans ?_
  · intro l
    dsimp only
    rw [← sub_mul,← Complex.ofReal_sub,← sub_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg w)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (he l) (sq_nonneg _)) (hf l)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold c
    field_simp
    ring
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hc hp).trans_eq (by unfold c; field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

