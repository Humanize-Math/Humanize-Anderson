import Critical.ContactQuarterGap
import Critical.ContactQuarterRow

/-! Uniform conjugation bound for the correction between the
half-time bridge and the quarter-time bridge. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay
open Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {G : KineticMatrix} {w k b M : ℝ} {ψ : C(UnitTorus,ℝ)}

private theorem weighted_corr :
    ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {ψ : C(UnitTorus,ℝ)} {w k : ℝ}, Gauge ψ k → 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      4*k*w ≤ b → ∀ u : UnitTorusL2,
        ‖Decay.weight ψ (Screen.corr (matrixHeat G hG) (w^2) u)‖ ≤ M/w^2*‖Decay.weight ψ u‖ := by
  obtain ⟨b,M,hb,hM,h⟩ := Shield.Alarm.Diag.weighted
  refine ⟨b,M,hb,hM,?_⟩
  intro G hG ψ w k hψ hw hu hπ hk u
  refine h hG hw hu hπ ψ ?_ u
  intro x y
  refine (le_abs_self _).trans ((hψ.lipschitz x y).trans ?_)
  rw [← mul_div_assoc,le_div_iff₀ hw,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hk dist_nonneg

theorem adjust_bound :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {ψ : C(UnitTorus,ℝ)} {w k : ℝ}, Gauge ψ k → 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      k*w ≤ η → ∀ u : UnitTorusL2,
        ‖Decay.weight ψ (adjust (matrixHeat G hG) (w^2) u)‖ ≤ C*‖Decay.weight ψ u‖ := by
  obtain ⟨b,M,hb,hM,hc⟩ := weighted_corr
  obtain ⟨d,N,hd,hN,he⟩ := matrix_cost
  let η := min (min (b/4) (d/4)) (Real.sqrt ((1/2)/(6+N)))
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,1+3*M,hp,by positivity,?_⟩
  intro G hG ψ w k hψ hw hu hπ hk u
  let v := Real.sqrt (w^2/2)
  have hv : 0 < v := by unfold v; positivity
  have hs : v^2 = w^2/2 := Real.sq_sqrt (by positivity)
  have hl : v ≤ w := (sq_le_sq₀ hv.le hw.le).mp (by rw [hs]; linarith [sq_nonneg w])
  have ht := hl.trans hu
  have hj := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*Real.pi)).trans hπ
  have h₀ : k*v ≤ η := (mul_le_mul_of_nonneg_left hl hψ.nonneg).trans hk
  have h₁ : 4*k*w ≤ b := by
    linarith only [hk.trans ((min_le_left _ _).trans (min_le_left (b/4) (d/4)) : η ≤ b/4)]
  have h₂ : 4*k*v ≤ d := by
    linarith only [h₀.trans ((min_le_left _ _).trans (min_le_right (b/4) (d/4)) : η ≤ d/4)]
  have h₃ : (k*v)^2*(6+N) ≤ 1/2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hψ.nonneg hv.le) (h₀.trans
      (min_le_right _ _ : η ≤ Real.sqrt ((1/2)/(6+N)))) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    exact (le_div_iff₀ (by positivity)).mp hh
  have h₄ : 4*k*v ≤ b := (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hψ.nonneg)).trans h₁
  let a := matrixHeat G hG
  have hf := free_weight hG hψ hv (he hG hv ht hj) h₂ h₃ (diff a (w^2) u)
  have ha := hc hG hψ hv ht hj h₄ u
  have hq := hc hG hψ hw hu hπ h₁ u
  rw [hs] at hf ha
  have ht' : ‖Decay.weight ψ (diff a (w^2) u)‖ ≤
      M/(w^2/2)*‖Decay.weight ψ u‖ + M/w^2*‖Decay.weight ψ u‖ := by
    rw [diff,ContinuousLinearMap.sub_apply,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add ha hq)
  rw [adjust,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (hf.trans
    (mul_le_mul_of_nonneg_left ht' (by positivity)))).trans_eq ?_)
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
