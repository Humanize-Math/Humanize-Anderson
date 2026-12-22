import Critical.ResetBudget
import Critical.StripFrame

noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Set Topology
open scoped NNReal FixedMass
local instance transitResetMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {a b N C r V : ℝ} {μ ν ρ : Law}


/-- Parameterize a physical step in the reverse order, with the
constant continuation on either side of the parameter interval. -/
def retreat (a b : ℝ) (t : ℝ) : ℝ :=
  b - (b-a)*((projIcc (0:ℝ) 1 zero_le_one t).1)

theorem retreat_zero : retreat a b 0 = b := by simp [retreat]
theorem retreat_one : retreat a b 1 = a := by simp [retreat]

theorem retreat_mem (hab : a ≤ b) (t : ℝ) : retreat a b t ∈ Icc a b := by
  let z := projIcc (0:ℝ) 1 zero_le_one t
  have hp := sub_nonneg.mpr hab
  exact ⟨by change a ≤ b-(b-a)*z.1; linarith only [mul_le_of_le_one_right hp z.2.2],
    sub_le_self _ (mul_nonneg hp z.2.1)⟩

theorem retreat_dist (hab : a ≤ b) (s t : ℝ) :
    dist (retreat a b s) (retreat a b t) ≤ (b-a)*dist s t := by
  have h := (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul t s
  rw [NNReal.coe_one,one_mul,dist_comm t s] at h
  rw [retreat,retreat,Real.dist_eq,sub_sub_sub_cancel_left,← mul_sub,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hab),← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)

private theorem scalar_motion {g : ℝ → ℝ} (h : 0 ≤ V)
    (hd : ∀ s t, dist (g s) (g t) ≤ V*dist s t) : Secant.Motion g V := by
  let K : ℝ≥0 := ⟨V,h⟩
  have hk : LipschitzWith K g := LipschitzWith.of_dist_le_mul hd
  refine ⟨hk.locallyLipschitz,fun t _ => ⟨?_⟩⟩
  let e : Secant.FieldSpace := fun _ => 1
  let F : Secant.FieldSpace → ℝ := fun z => g (z 0)
  have hl : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun x y =>
    (hd _ _).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) h)
  refine ⟨F,fun t => t • e,{0},fun _ => e,fun _ => 1,fun _ _ => zero_le_one,
    by simp,?_,⟨K,univ,univ_mem,hl.lipschitzOnWith⟩,?_,?_⟩
  · intro j _
    apply Eventually.of_forall
    rintro ⟨x,u⟩
    simpa only [F,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,Real.dist_eq,
      add_sub_cancel_left] using hd ((x+u • e) 0) (x 0)
  · simpa only [Finset.sum_singleton,one_smul] using (hasDerivAt_id' t).smul_const e
  exact Eventually.of_forall fun x => by simp [F,e]

theorem retreat_motion {g : ℝ → ℝ} (hab : a ≤ b)
    (h : Trajectory.Slow g a b V) (hv : 0 ≤ V) :
    Secant.Motion (fun t => g (retreat a b t)) (V*(b-a)) := by
  have hu {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (he : s ≤ t) :
      dist (g t) (g s) ≤ V * dist t s := by
    have hh : Trajectory.Slow g s t V :=
      ⟨h.1.mono (Icc_subset_Icc hs.1 ht.2),fun u hx => h.2 u ⟨hs.1.trans hx.1,hx.2.trans_le ht.2⟩⟩
    rw [Real.dist_eq t s,abs_of_nonneg (sub_nonneg.mpr he)]
    exact hh.cost he
  apply scalar_motion (mul_nonneg hv (sub_nonneg.mpr hab))
  intro s t
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (retreat_dist hab s t) hv)
  rcases le_total (retreat a b t) (retreat a b s) with he|he
  · exact hu (retreat_mem hab t) (retreat_mem hab s) he
  rw [dist_comm,dist_comm (retreat a b s)]
  exact hu (retreat_mem hab s) (retreat_mem hab t) he

end Critical.RealAxis
