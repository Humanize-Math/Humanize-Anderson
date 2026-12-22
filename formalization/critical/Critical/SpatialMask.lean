import Critical.SpatialNear

/-! A nearby insertion is charged only where its actual cutoff mask
is active. The charge decays away from that set. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Decay Method.MeanPath
variable {κ η k l t n : ℝ} {x : UnitTorus}

def MaskPrice (m : C(UnitTorus,ℝ)) (x : UnitTorus) (s κ A : ℝ) :=
  ∀ y, m y ≠ 0 → Real.exp (-(κ/3)*(dist x y/s)) ≤ A

theorem W_mask_price (hs : 0 < s) (hu : s ≤ 1) (hk : 0 ≤ κ) (he : η ≤ κ/2)
    (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (ha : MaskPrice m x s κ A) (u : UnitTorusL2) :
    W x s κ (Screen.multiplication m u) ≤ A * W x s η u := by
  let g : C(UnitTorus,ℂ) := ⟨fun x => (m x:ℂ),Complex.continuous_ofReal.comp m.continuous⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusMultiplication_coe g u,torusMultiplication_coe
    (unitTorusExponentialWeight (radial x s κ)) (Screen.multiplication m u),
    torusMultiplication_coe (unitTorusExponentialWeight (radial x s η)) u] with y hy h₁ h₂
  rw [Decay.weight,Decay.weight,h₁,h₂,Screen.multiplication,hy,norm_mul,norm_mul,norm_mul]
  change ‖(Real.exp (radial x s κ y):ℂ)‖ * (‖(m y:ℂ)‖ * ‖u y‖) ≤
    A * (‖(Real.exp (radial x s η y):ℂ)‖ * ‖u y‖)
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_real,
    Real.norm_of_nonneg (hm y).1,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hz : m y = 0
  · rw [hz,mul_zero]; positivity
  have hb := (screeningDistanceWeight_bounds x y hs hu (show 0 ≤ κ-η by linarith)).1
  rw [dist_comm y x] at hb
  have hp : radial x s κ y - radial x s η y = -screeningDistanceWeight x s (κ-η) y := by
    simp only [radial,screeningDistanceWeight,ContinuousMap.neg_apply,ContinuousMap.coe_mk]
    ring
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (hm y).2).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (ha y hz) (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,hp]
  refine (neg_le_neg hb).trans ?_
  rw [show -((κ-η)/s*(2*dist x y/3)) = -((κ-η)*2/3)*(dist x y/s) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem W_near (ht : 0 < t) (hn : 0 < n) (hM : 0 ≤ M) (hs : 0 < s) (hu : s ≤ 1)
    (hk : 0 ≤ κ) (he : η ≤ κ/2)
    (hg : Gauge (radial x s κ) k) (hg' : Gauge (radial x s η) l)
    (hsm : t/n^2*(4*k)^2 ≤ 1) (hsm' : t/n^2*(4*l)^2 ≤ 1)
    (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (ha : MaskPrice m x s κ A) (u : UnitTorusL2) :
    W x s κ (Screen.correction M t (Sync.heat ht hn) (Screen.multiplication m) u) ≤
      M/t*shortCost^2*A*W x s η u := by
  have hc := shortCost_pos
  rw [Screen.correction,cropped_sym,ContinuousLinearMap.smul_apply,W,map_smul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (div_nonneg hM ht.le),
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have h₁ := W_mask_price hs hu hk he m hm hA ha (Sync.heat ht hn u)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (cropped_near ht hn hg' hsm' u) hA)
  have h₃ := (cropped_near ht hn hg hsm (Screen.multiplication m (Sync.heat ht hn u))).trans
    (mul_le_mul_of_nonneg_left h₂ hc.le)
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ M/t)).trans_eq (by unfold W; ring)

end Critical.Shield.Spatial
