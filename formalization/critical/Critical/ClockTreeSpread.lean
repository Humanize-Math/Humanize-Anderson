import Critical.ClockTreeDecay

/-! An exponential cluster estimate for the actual six-branch tensor. -/
noncomputable section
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


open Trajectory.FirstContact
variable {κ A D' E : ℝ} {w : ℝ}
local notation "r" => Real.exp x



theorem output_spread :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {x : ℝ}, Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      ∀ z : Record.Box, Spread b (Real.exp x) B (output (HeatVectors.a z) x x) := by
  obtain ⟨C,c,_,hc,hs⟩ := Spatial.smooth
  obtain ⟨B,hB,h⟩ := branch_decay hc
  obtain ⟨H,hh⟩ := heat_bound (2*c)
  refine ⟨6*B*H^6,c/3,by positivity,by positivity,?_⟩
  intro x hx hp z p i j
  have he (q l m : Fin 3) (hu : ∀ a, a = q ∨ a = l ∨ a = m) :=
    h (hh hx) hx (hs (Real.exp_pos _) hx hp hc le_rfl) z p q l m hu i j
  simp only [output,table,six]
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add
          ((norm_add_le ..).trans (add_le_add (he 0 1 2 (by decide)) (he 0 2 1 (by decide))))
          (he 1 0 2 (by decide))))
        (he 1 2 0 (by decide))))
      (he 2 0 1 (by decide))))
    (he 2 1 0 (by decide))).trans_eq ?_)
  rw [show 6*3 = 18 by decide]
  ring

theorem delta_spread {U : Vertices → ℂ} {a b C K : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hu : Spread a r K U) (z : Record.Box) (hv : Spread b r C (output (HeatVectors.a z) x x))
    (p : ℂ) (hp : ‖p‖ ≤ 1) :
    Spread (min a b) r (K+C) (fun u => U u - p^2 * output (HeatVectors.a z) x x u) := by
  intro u i j
  rw [add_div,add_mul]
  refine (norm_sub_le ..).trans <| add_le_add ((hu u i j).trans ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg dist_nonneg (Real.exp_pos _).le)
  · rw [norm_mul,norm_pow]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)).trans
      (hv u i j)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg dist_nonneg (Real.exp_pos _).le)

theorem spread_angular {U : Vertices → ℂ} {a K J : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hu : Spread a r K U) (hc : Continuous U) (hj : SpatialCost (a/64/16) J) :
    Force.cost (a/64/1024) x U ≤ K*(1+J)^7 := by
  letI : BorelSpace Vertices := ends_borel
  let F (z : Vertices) : ℂ := ↑(K/r^(6*3)*Real.exp (-(a/64*(extent z/r))))
  have he (z) : ‖F z‖ = K/r^(6*3)*Real.exp (-(a/64*(extent z/r))) := by
    unfold F
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hs : Spread (a/64) r K F := by
    intro z i j
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (extent_dist z i j) (Real.exp_pos _).le) (by positivity)
  have hc' : Continuous F := by unfold F extent; fun_prop
  have hf (v : UnitTorus) (z : Vertices) : F (fun i => z i+v) = F z := by
    simp only [F,extent,dist_add_right]
  refine le_trans ?_ (hs.cost_bound (by positivity) hK (by decide) (by decide) hj hc' hf)
  unfold Force.cost
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine integral_mono ((weighed_cont hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((weighed_cont hc').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_
  intro z
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let D (ij : Tip × Tip) := dist (z ij.1) (z ij.2)
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have he' : extent z ≤ 64*dist (z i) (z j) :=
    extent_le (by decide) dist_nonneg fun k l => hh (k,l) (Finset.mem_univ _)
  rw [he]
  refine (hu z i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [neg_le_neg_iff]
  convert mul_le_mul_of_nonneg_left he' (show 0 ≤ a/64/r by positivity) using 1 <;> ring

end Triple
end Critical.TwoLoop.Physical.Character

