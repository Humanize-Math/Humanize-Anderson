import FixedMass.PhysicalCoarseDiagonalPeriodLimit
import PAM4D.GrowingSchwartzHeatImage

/-! Positive compact heat-time windows for the rescaled §5.1 tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

private def coarseCenteredLift (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) : Coordinates 4 :=
  fun j ↦ (AddCircle.equivIco L (-(L/2)) (x j) : ℝ)

private theorem coarseCenteredLift_projection (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    torusProjection4 L (coarseCenteredLift L x) = x := by
  funext j
  exact (AddCircle.equivIco L (-(L/2))).symm_apply_apply (x j)

private theorem coarseCenteredLift_norm (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    ‖coarseCenteredLift L x‖ = ‖x‖ ∧ ‖x‖ ≤ L/2 := by
  have hL : 0 < L := Fact.out
  let u := coarseCenteredLift L x
  have hCoord (j : Fin 4) : ‖u j‖ = ‖x j‖ ∧ ‖u j‖ ≤ L/2 := by
    have h := (AddCircle.equivIco L (-(L/2)) (x j)).property
    change u j ∈ Ico (-(L/2)) (-(L/2)+L) at h
    have hv : |u j| ≤ L/2 := abs_le.mpr ⟨h.1,by linarith only [h.2]⟩
    have hEq : ‖(u j : AddCircle L)‖ = |u j| := (AddCircle.norm_coe_eq_abs_iff L hL.ne').2
      (by simpa only [abs_of_pos hL] using hv)
    have hProj : (u j : AddCircle L) = x j := congrFun (coarseCenteredLift_projection L x) j
    rw [hProj] at hEq
    exact ⟨(Real.norm_eq_abs _).trans hEq.symm,hv⟩
  have hEq : ‖u‖ = ‖x‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j ↦ (hCoord j).1.trans_le (norm_le_pi_norm x j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j ↦ (hCoord j).1.symm.trans_le (norm_le_pi_norm u j))
  exact ⟨hEq,hEq.symm.trans_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ (hCoord j).2)⟩

theorem exists_coarseCenteredLift_norm_eq (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    ∃ a : Coordinates 4, torusProjection4 L a = x ∧ ‖a‖ = ‖x‖ :=
  ⟨coarseCenteredLift L x,coarseCenteredLift_projection L x,(coarseCenteredLift_norm L x).1⟩

theorem exists_coarseCenteredLift_mem (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    ∃ a : Coordinates 4, torusProjection4 L a = x ∧ a ∈ centeredCoarsePeriodCell L := by
  refine ⟨coarseCenteredLift L x,coarseCenteredLift_projection L x,mem_univ_pi.2 fun j ↦ ?_⟩
  have h := (AddCircle.equivIco L (-(L/2)) (x j)).property
  simpa only [coarseCenteredLift,show -(L/2)+L = L/2 by ring] using h

private theorem coarse_norm_sq_le_squareSum (x : Coordinates 4) : ‖x‖^2 ≤ squareSum x := by
  have hx : ‖x‖ ≤ Real.sqrt (squareSum x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ by
    apply (Real.le_sqrt (norm_nonneg _) (squareSum_nonneg _)).2
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (Real.sq_sqrt (squareSum_nonneg _))

set_option maxHeartbeats 850000 in
theorem exists_coarsePeriodic_heat_gaussian_bound_on_window {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L t : ℝ} [Fact (0 < L)], 2*Real.sqrt T ≤ L → t ∈ Icc τ T →
      ∀ x : PAMTorus L, compactTorusHeat4 L t x ≤ B * Real.exp (-(‖x‖^2/(8*T))) := by
  obtain ⟨C,hC,hImage⟩ := periodHeat4Real_local_image_error_scaled
  let A := ((4*Real.pi*τ)^2)⁻¹
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A+C*τ⁻¹^2,by positivity,?_⟩
  intro L t _ hL ht x
  have ht₀ := hτ.trans_le ht.1
  let a := coarseCenteredLift L x
  have ha := coarseCenteredLift_norm L x
  have hProj : compactTorusHeat4 L t x = periodHeat4Real L t a := by
    rw [← coarseCenteredLift_projection L x,compactTorusHeat4_projection]
  rw [hProj]
  have hL' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by norm_num : (0 : ℝ) ≤ 2)).trans hL
  have hI := hImage ht₀ hL' a (ha.1.trans_le ha.2)
  have hInv : t⁻¹^2 ≤ τ⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) (inv_anti₀ hτ ht.1) 2
  have hClose : ‖x‖^2 ≤ (L/2)^2 := pow_le_pow_left₀ (norm_nonneg _) ha.2 2
  have hExpI : Real.exp (-L^2/(32*t)) ≤ Real.exp (-(‖x‖^2/(8*T))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_le_neg_iff]
    calc
      _ ≤ (L/2)^2/(8*T) := div_le_div_of_nonneg_right hClose (by positivity)
      _ = L^2/(32*T) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg L) (by positivity)
        (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
  have hImg : |periodHeat4Real L t a-euclideanHeat4 t a| ≤ C*τ⁻¹^2*Real.exp (-(‖x‖^2/(8*T))) := by
    have hI' : |periodHeat4Real L t a-euclideanHeat4 t a| ≤ C * Real.exp (-L^2/(32*t)) / t^2 :=
      (le_div_iff₀ (sq_pos_of_pos ht₀)).2 (by rw [mul_comm]; exact hI)
    rw [div_eq_mul_inv,← inv_pow] at hI'
    exact (hI'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hExpI hC) hInv (by positivity) (by positivity))).trans_eq (by ring)
  have hSq : ‖x‖^2 ≤ squareSum a := ha.1.symm ▸ coarse_norm_sq_le_squareSum a
  have hExp : Real.exp (-squareSum a/(4*t)) ≤ Real.exp (-(‖x‖^2/(8*T))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_le_neg_iff]
    calc
      _ ≤ squareSum a/(8*T) := div_le_div_of_nonneg_right hSq (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (squareSum_nonneg _) (by positivity) (by linarith only [ht.2,hT])
  have hEuc : euclideanHeat4 t a ≤ A*Real.exp (-(‖x‖^2/(8*T))) := by
    unfold euclideanHeat4
    refine mul_le_mul ?_ hExp (Real.exp_nonneg _) hA
    exact inv_anti₀ (show 0 < (4*Real.pi*τ)^2 by positivity) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ht.1 (by positivity)) 2)
  calc
    _ = (periodHeat4Real L t a - euclideanHeat4 t a) + euclideanHeat4 t a := (sub_add_cancel _ _).symm
    _ ≤ _ := (add_le_add ((le_abs_self _).trans hImg) hEuc).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem tendsto_coarsePeriodicHeat_moving_time {ι : Type*} {l : Filter ι} (L t : ι → ℝ)
    (hL : Tendsto L l atTop) {s : ℝ} (hs : 0 < s) (ht : Tendsto t l (𝓝 s)) (x : Coordinates 4) :
    Tendsto (fun i ↦ periodHeat4Real (L i) (t i) x) l (𝓝 (euclideanHeat4 s x)) := by
  obtain ⟨B,hB,hWindow⟩ := periodHeat4Real_sub_euclidean_eighth (half_pos hs) (by positivity : 0 < 2*s)
  let C := B*(1+‖periodLiftEndpointJoin ℝ (x,0)‖^8)
  have hT : ∀ᶠ i in l, t i ∈ Icc (s/2) (2*s) := ht (Icc_mem_nhds (by linarith only [hs]) (by linarith only [hs]))
  have hPeriod : Tendsto (fun i ↦ periodHeat4Real (L i) (t i) x - euclideanHeat4 (t i) x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hR := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 8 by norm_num)).comp hL).const_mul C
    rw [mul_zero] at hR
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hR
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ),hL.eventually_ge_atTop (2*Real.sqrt (2*s)),hT] with i hi hi' hTi
    have h := hWindow hi hi' hTi x 0
    have hi₀ := zero_le_one.trans hi
    change ‖periodHeat4Real (L i) (t i) x - euclideanHeat4 (t i) x‖ ≤ C * (L i)^(-8 : ℝ)
    rw [Real.rpow_neg hi₀,show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    simpa only [C,Real.norm_eq_abs,sub_zero,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
  have hEuc : Tendsto (fun i ↦ euclideanHeat4 (t i) x) l (𝓝 (euclideanHeat4 s x)) := by
    have hC : ContinuousAt (fun v : ℝ ↦ euclideanHeat4 v x) s := by
      unfold euclideanHeat4
      refine (((continuous_const.mul continuous_id).pow 2).continuousAt.inv₀ (by positivity)).mul ?_
      exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
        ((continuous_const.mul continuous_id).continuousAt) (by positivity)))
    exact hC.tendsto.comp ht
  have h := hPeriod.add hEuc
  rw [zero_add] at h
  exact h.congr (fun _ ↦ sub_add_cancel _ _)

end FixedMass
