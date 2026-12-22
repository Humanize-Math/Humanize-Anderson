import PaperAlignment.CommonSwitch

/-! The positive smoothing width can be chosen below 1/100. The mass
term in D is removed from the heat so its Fourier symbol at zero is one. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open RealAxis RealAxis.HeatSymbol Decay Decay.MatrixLine
open Critical.Decay
open Trajectory.FirstContact.Contact

namespace MatrixSmoothing


variable {G : KineticMatrix} {w k b M : ℝ} {ψ : C(UnitTorus,ℝ)}

private theorem weighted_corr :
    ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {ψ : C(UnitTorus,ℝ)} {w k : ℝ}, Decay.Gauge ψ k → 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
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

theorem shift_bound :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {ψ : C(UnitTorus,ℝ)} {w k : ℝ}, Decay.Gauge ψ k → 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      k*w ≤ η → ∀ {v : ℝ}, 0 < v → v ≤ w → ∀ u : UnitTorusL2,
        ‖Decay.weight ψ (shift (matrixHeat G hG) (w^2) (v^2) u)‖ ≤ C*‖Decay.weight ψ u‖ ∧
        ‖Decay.weight ψ (green (matrixHeat G hG) (v^2) u)‖ ≤ 2*v^2*‖Decay.weight ψ u‖ := by
  obtain ⟨b,M,hb,hM,hc⟩ := weighted_corr
  obtain ⟨d,N,hd,hN,he⟩ := matrix_cost
  let η := min (min (b/4) (d/4)) (Real.sqrt ((1/2)/(6+N)))
  have hp : 0 < η := by unfold η; positivity
  refine ⟨η,1+4*M,hp,by positivity,?_⟩
  intro G hG ψ w k hψ hw hu hπ hk v hv hl u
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
  refine ⟨?_, free_weight hG hψ hv (he hG hv ht hj) h₂ h₃ u⟩
  have hf := free_weight hG hψ hv (he hG hv ht hj) h₂ h₃ (shiftDiff a (w^2) (v^2) u)
  have ha := hc hG hψ hv ht hj h₄ u
  have hq := hc hG hψ hw hu hπ h₁ u
  have ht' : ‖Decay.weight ψ (shiftDiff a (w^2) (v^2) u)‖ ≤
      M/v^2*‖Decay.weight ψ u‖ + M/v^2*‖Decay.weight ψ u‖ := by
    rw [shiftDiff,ContinuousLinearMap.sub_apply,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add ha (hq.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_left₀ hv.le hl 2))
      (norm_nonneg _))))
  rw [shift,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl (hf.trans
    (mul_le_mul_of_nonneg_left ht' (by positivity)))).trans_eq ?_)
  field_simp
  ring

end MatrixSmoothing
end Critical.Shield.Reset
