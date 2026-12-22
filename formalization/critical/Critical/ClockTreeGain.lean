import Critical.ClockTreeSpread
import Critical.ShortCubicNatural

/-! An angular estimate from a weak global cluster bound. Only one power of the auxiliary small parameter is spent. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.TreeMoment
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance gainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {n : ℕ} {κ x K B N q : ℝ} {C : Ends (Fin n) → ℂ}

private theorem gain_step (hq : 0 < q) (y : ℝ) :
    Real.exp y ≤ q⁻¹ + q^2048 * Real.exp (2049*y) := by
  by_cases h : Real.exp y ≤ q⁻¹
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hh : 1 ≤ q * Real.exp y := by
    rw [← div_le_iff₀' hq,one_div]
    exact (not_le.mp h).le
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have he : Real.exp (2049*y) = Real.exp y ^ 2048 * Real.exp y := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num
    ring_nf
  rw [he,← mul_assoc,← mul_pow]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hh)

theorem interpolate (hc : Continuous C) (hq : 0 < q) :
    cost (κ/2049) x C ≤ q⁻¹ * cost 0 x C + q^2048 * cost κ x C := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  let w := Real.exp x
  have hi (a : ℝ) : Integrable (weighed a w C) volume :=
    (weighed_cont hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z) : weighed (κ/2049) w C z ≤
      q⁻¹ * weighed 0 w C z + q^2048 * weighed κ w C z := by
    have hg := gain_step hq (4*(κ/2049)*(extent z/w))
    rw [show 2049*(4*(κ/2049)*(extent z/w)) = 4*κ*(extent z/w) by ring] at hg
    unfold weighed
    simpa only [mul_zero,zero_mul,Real.exp_zero,one_mul,add_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right hg (norm_nonneg (C z))
  have ha := (hi 0).const_mul q⁻¹
  have hb := (hi κ).const_mul (q^2048)
  have hh := integral_mono (hi (κ/2049)) (ha.add hb) he
  simp only [Pi.add_apply,integral_add ha hb,integral_const_mul] at hh
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (show 0 ≤ w^4 by positivity))
    (show 0 ≤ w^(2*n) by positivity)).trans_eq ?_
  unfold cost w
  ring


end Critical.Shield.Alarm.Mass.Force.TreeMoment


namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


variable {F : Vertices → ℂ} {b J K : ℝ}

theorem second_of_cost (hb : 0 < b) (hc : Continuous F)
    (hu : Force.cost b x F ≤ K) :
    Second x F ((1+(4/b)^2)*K*(radiusTime x)^2) := by
  letI : BorelSpace Vertices := ends_borel
  intro i j
  have hw := Real.exp_pos x
  have hh (u : Vertices) : radiusTime x+dist (u i) (u j)^2 ≤
      ((1+(4/b)^2)*radiusTime x)*Real.exp (4*b*(extent u/Real.exp x)) := by
    refine (Projection.price_exp hb hw (dist_nonneg : 0 ≤ dist (u i) (u j))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    exact mul_le_mul (by linarith only [hb]) (div_le_div_of_nonneg_right
      (extent_dist u i j) hw.le) (div_nonneg dist_nonneg hw.le) (by positivity)
  have he := (weighed_cont (κ:=b) (w:=Real.exp x) hc).integrable_of_hasCompactSupport
    (μ:=volume) (HasCompactSupport.of_compactSpace _)
  let A := (1+(4/b)^2)*radiusTime x
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (add_nonneg (Mass.pos _).le
    (sq_nonneg _)) (norm_nonneg _)) (he.const_mul A) ?_).trans ?_
  · filter_upwards with u
    exact (mul_le_mul_of_nonneg_right (hh u) (norm_nonneg _)).trans_eq (mul_assoc ..)
  rw [integral_const_mul]
  have h₀ : (∫ u, weighed b (Real.exp x) F u) ≤ K*radiusTime x := by
    rw [Force.cost,div_le_iff₀ (by positivity)] at hu
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Real.exp x^4 by positivity)
    exact hu.trans_eq (by unfold radiusTime; ring)
  exact (mul_le_mul_of_nonneg_left h₀ (by unfold A; have := Mass.pos x; positivity)).trans_eq
    (by unfold A; ring)

theorem second_price (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {x Y s : ℝ} {F : Vertices → ℂ}, Continuous F →
      Spread b (Real.exp x) K F → 0 < s →
      (∫ u, ‖F u‖) ≤ Y*radiusTime x →
      Second x F (B*(s⁻¹*Y+s^2048)*(radiusTime x)^2) := by
  obtain ⟨J,hj⟩ := spatial_cost (show 0 < b/64/16 by positivity)
  let κ := b/64/1024/2049
  let M := K*(1+J)^7
  have hm : 0 ≤ M := by unfold M; have := hj.bound; positivity
  have hk : 0 < κ := by unfold κ; positivity
  let A := 1+(4/κ)^2
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*(1+M),by positivity,?_⟩
  intro x Y s F hc he hs h
  have h₀ : Force.cost 0 x F ≤ Y := by
    rw [cost_three,div_le_iff₀ (scaling_pos _ _)]
    exact h
  have hi : Force.cost κ x F ≤ s⁻¹*Y+s^2048*M :=
    (TreeMoment.interpolate hc hs).trans (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
      (mul_le_mul_of_nonneg_left (spread_angular hb hK he hc hj) (by positivity)))
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_left ((integral_nonneg fun _ => norm_nonneg _).trans h)
    (Mass.pos _)
  intro i j
  refine (second_of_cost hk hc hi i j).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  change A * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  linarith only [show 0 ≤ M*(s⁻¹*Y) by positivity,show 0 ≤ s^2048 by positivity]

end Triple
end Critical.TwoLoop.Physical.Character

