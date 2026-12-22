import Critical.ClockProfileFar

/-! Interpolate the unweighted first cumulant with exponential spatial concentration. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 175000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


variable {κ A R H : ℝ} {Y : Ends (Fin 1) → ℂ}

theorem projection_integral (hw : radiusTime x ≤ 1) (hk : 0 < κ) (ha : 1 ≤ a)
    (hA : 0 ≤ A) (h : Spread κ w A Y) (hH : SpatialCost (κ/2/2/64/16) H)
    (hy : Continuous Y) :
    (∫ z, ‖weighted x k Y z‖) ≤
      allowance k*(1+(32/κ)^2)*a^2*(w^2*∫ z, ‖Y z‖) +
        fixedCharge (κ/2) k*(A/a^16)*(1+H)^7 := by
  let c := allowance k*(1+(32/κ)^2)*a^2*w^2
  let B := far κ a x
  have hc : 0 ≤ c := by have := allowance_nonneg k; unfold c; positivity
  letI : BorelSpace (Ends (Fin 1)) := ends_borel
  have hi := (hy.norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)).const_mul c
  have hf : Continuous (weighted x k Y) :=
    ((test_cont k x).comp (show Continuous
      (fun z : Ends (Fin 1) => (z (0,false),z (0,true))) by fun_prop)).mul hy
  have hg := (hf.norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)).indicator (far_meas κ a x)
  have he (z) : B.indicator (fun z => ‖weighted x k Y z‖) z =
      ‖weighted x k (B.indicator Y) z‖ := by
    by_cases hz : z ∈ B <;> simp [weighted,hz]
  have hu := charged k hw (half_pos hk) (by positivity)
    (far_spread hk (zero_lt_one.trans_le ha) hA h) hH
  rw [← mul_assoc _ (w^2),← integral_const_mul]
  refine le_trans ?_ (add_le_add le_rfl hu)
  simp_rw [← show ∀ z, B.indicator (fun z => ‖weighted x k Y z‖) z =
      ‖weighted x k ((far κ a x).indicator Y) z‖ from he]
  rw [← integral_add hi hg]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.add hg) (.of_forall ?_)
  intro z
  change ‖weighted x k Y z‖ ≤ c*‖Y z‖ + B.indicator (fun z => ‖weighted x k Y z‖) z
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    exact le_add_of_nonneg_left (mul_nonneg hc (norm_nonneg _))
  · rw [indicator_of_not_mem hz,add_zero,weighted,norm_mul]
    exact mul_le_mul_of_nonneg_right (near_weight k hw hk ha z hz) (norm_nonneg _)

end Projection

end Critical.TwoLoop.Physical
