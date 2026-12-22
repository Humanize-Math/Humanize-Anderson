import Critical.ClockFrozenMoments

/-! Jacobi's derivative formula for the measured real symmetric matrix in the physical cube. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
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

open Quadrature Trajectory.Body LinearFlow.Meter
variable {d : Modes.Sample Z} {b v : Trajectory.Body} {M t : ℝ}
local notation "πₖ" => Trajectory.Body.kinetic

variable {Q : ℝ → KineticMatrix} {H : KineticMatrix}

theorem matrix_local (h : ∀ i j, HasDerivAt (fun u => Q u i j) (H i j) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 0, ∀ i j, |Q u i j-Q 0 i j| ≤ C*|u| := by
  choose L hL he using fun i j => local_change (h i j)
  let C := ∑ i, ∑ j, L i j
  have hc : ∀ i j, L i j ≤ C := fun i j => (Finset.single_le_sum (f:=L i)
    (fun j _ => hL i j) (Finset.mem_univ _)).trans (Finset.single_le_sum
      (f:=fun i => ∑ j, L i j) (fun i _ => Finset.sum_nonneg fun j _ => hL i j) (Finset.mem_univ _))
  refine ⟨C,(hL 0 0).trans (hc 0 0),?_⟩
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  exact (he i j).mono fun u hu => hu.2.trans (mul_le_mul_of_nonneg_right (hc i j) (abs_nonneg _))

theorem quadratic_zero {F : ℝ → ℝ} {C : ℝ} (hz : F 0 = 0)
    (h : ∀ᶠ u in 𝓝 0, |F u| ≤ 428*(C*|u|)^2) : HasDerivAt F 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Tendsto (fun u : ℝ => 428*C^2 * |u|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using (((continuous_id' : Continuous (fun t : ℝ => t)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).abs.const_mul (428*C^2)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [h.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)),self_mem_nhdsWithin] with u hu hn
  rw [slope_def_field,hz,sub_zero,sub_zero,sub_zero,Real.norm_eq_abs,abs_div,
    div_le_iff₀ (abs_pos.mpr (show u ≠ 0 from hn))]
  exact hu.trans_eq (by ring)

theorem determinant_deriv (hg : 0 < Real.sqrt (Q 0).det) (hG : matrixCube (Q 0) (1/8))
    (h : ∀ i j, HasDerivAt (fun u => Q u i j) (H i j) 0) :
    HasDerivAt (fun u => Real.sqrt (Q u).det)
      (Real.sqrt (Q 0).det * (((Q 0)⁻¹*H).trace/2)) 0 := by
  obtain ⟨C,hC,hc⟩ := matrix_local h
  let c := Real.sqrt (Q 0).det
  let F (u : ℝ) := (Real.sqrt (Q u).det/c-1)/2 - ((Q 0)⁻¹*(Q u-Q 0)).trace/4
  have hz : F 0 = 0 := by simp [F,c,div_self hg.ne']
  have hb : ∀ᶠ u in 𝓝 0, |F u| ≤ 428*(C*|u|)^2 := by
    have hu : Continuous (fun u : ℝ => C*|u|) := by fun_prop
    filter_upwards [hc,hu.continuousAt.eventually (gt_mem_nhds
      (by norm_num : C*|(0:ℝ)| < 1/64))] with u hh hk
    have hv := (determinant_bound (Z:=Q u-Q 0) hg hG hh hk.le).1
    rwa [show Q 0+(Q u-Q 0) = Q u by abel] at hv
  have ht : HasDerivAt (fun u => ((Q 0)⁻¹*(Q u-Q 0)).trace/4) (((Q 0)⁻¹*H).trace/4) 0 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply]
    exact (HasDerivAt.sum (u := Finset.univ) (A := fun i u =>
      ∑ j, (Q 0)⁻¹ i j * (Q u j i - Q 0 j i))
      (fun i _ => HasDerivAt.sum (u := Finset.univ) (A := fun j u =>
        (Q 0)⁻¹ i j * (Q u j i - Q 0 j i))
        (fun j _ => ((h j i).sub_const _).const_mul _))).div_const 4
  have hd := (((((quadratic_zero hz hb).add ht).const_mul 2).add_const 1).mul_const c)
  apply HasDerivAt.congr_deriv (hd.congr_of_eventuallyEq (.of_forall fun u => ?_))
  · unfold c;ring
  · dsimp only [F,c]
    field_simp
    ring

theorem clock_deriv {p : ℝ → ℝ} {z : ℝ}
    (hG : matrixCube (Q 0) (1/32)) (hp : 0 < p 0) (hd : HasDerivAt p z 0)
    (h : ∀ i j, HasDerivAt (fun u => Q u i j) (H i j) 0) :
    HasDerivAt (fun u => Real.sqrt (Q u).det / (Return.d₀ * p u))
      (Real.sqrt (Q 0).det / (Return.d₀ * p 0) * (((Q 0)⁻¹*H).trace/2 - z/p 0)) 0 := by
  have hg : 0 < Real.sqrt (Q 0).det := by
    linarith only [abs_le.mp (Return.det_control (by norm_num) le_rfl hG)]
  have he := determinant_deriv hg (fun i j => (hG i j).trans (by norm_num)) h
  have hh := Return.d₀_range.1
  apply HasDerivAt.congr_deriv (he.div (hd.const_mul Return.d₀) (mul_pos hh hp).ne')
  field_simp
  ring

end Critical.TwoLoop.Physical.Frozen
