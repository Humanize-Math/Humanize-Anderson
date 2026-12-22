import Critical.ShortCubicFull
import Critical.AlarmPairHeat

/-! The covariance pinning agrees with subtracting the physical constant-mode
variance. No error in the value of the diagonal coefficient is introduced. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}


variable {n : ℕ} {κ : ℝ} {F : Ends (Fin n) → ℂ}


theorem coefficient_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (hi : Inputs V D a x) :
    coefficient μ V x = (PairHeat.charge μ V:ℂ) :=
  PairHeat.pair_mass μ hi

theorem pinned_smear (e : Order n) (x : ℝ) (z : Fin (2*n-1) → UnitTorus) :
    smear x (Segment.site e z) = (compactDiagonalProfile4 1 (radiusTime x/16) z : ℂ) := by
  rw [smear,compactDiagonalProfile4,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  let f (i : Fin ((2*n-1)+1)) :=
    torusHeatKernel 1 (radiusTime x/16) (Fin.cons (α := fun _ => UnitTorus) 0 z i,u)
  change (∏ i, f (e i)) = _
  rw [Equiv.prod_comp e f,Fin.prod_univ_succ]
  simp only [f,Fin.cons_zero,Fin.cons_succ,torusHeatKernel,zero_sub,compactTorusHeat4_even,
    Complex.ofReal_mul,Complex.ofReal_prod]

theorem pinned_mass (hi : Inputs V D a x) (hs : Stationary μ V x) (e : Order n) :
    (∫ z, curve μ V e x z) = physicalArityFullMass μ (peeling x) V n := by
  have hc : Continuous (tensor (I := Fin n) μ V x) := hi.tensor_cont μ
  have he := wilsonEndpointRelativeMass_eq_global e.symm _ hc (station hs)
  simpa only [one_pow,one_smul,physicalArityFullMass,wilsonEndpointRelativeProfile,
    curve,Segment.site,Equiv.symm_symm,tensor,comp_apply] using he

theorem defect_exp (hi : Inputs V D a x) (hs : Stationary μ V x) (hk : 0 < κ) :
    defect μ V x ≤ polyFee (1024*κ)*cost κ x (PairHeat.cleared μ V x) := by
  let e := coarseCovarianceOrder
  have he : removeCumulantDiagonal (radiusTime x/16) (curve μ V e x) =
      PairHeat.cleared μ V x ∘ Segment.site e := by
    funext z
    rw [removeCumulantDiagonal,compactDiagonalProjection4,pinned_mass hi hs e,
      ← pinned_smear e x z]
    have hc : physicalArityFullMass μ (peeling x) V 2 = (PairHeat.charge μ V:ℂ) :=
      coefficient_eq μ hi
    rw [hc]
    rfl
  change observe (n := 2) x (curve μ V e x) ≤ _
  rw [observe,if_pos rfl,he]
  refine raw_exp e (PairHeat.cleared_cont μ (PairHeat.limited hi) x) ?_ x hk
  intro u z
  simpa only [comp_def,add_comm u] using PairHeat.cleared_shift hs u z

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
