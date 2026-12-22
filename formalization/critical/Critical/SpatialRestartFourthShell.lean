import Critical.SpatialRestartFourthBalance
import Critical.SpatialRestartFourthPower
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Method Fourth
variable {u v : UV} {hG : matrixCube G (1/8)}
local notation "α" => matrixHeat G hG

theorem point_shell (m : Smooth s κ C) (ht : 0 < t) (hu : t ≤ s^2) :
    ∀ᵐ x ∂ν, ‖heat α (t/4) (green α (3*(t/4)) v) x‖ ≤ 6*C * W x s κ v := by
  let d := t/4
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < 3*d := by positivity
  have hs : 3*d ≤ t := by unfold d; linarith
  let F := green α (3*d) v
  have hc := m.nn
  filter_upwards [value_ae hG hd F] with x hx
  rw [←hx]
  refine (m.observe hG hd (by unfold d; linarith) x F).trans ?_
  have hf := m.free hG hD (hs.trans hu) x v
  exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ C/d by positivity)).trans_eq (by field_simp; ring)

theorem point_slice (m : Smooth s κ C) (n : ℕ) (ht : 0 < t) (hu : t ≤ s^2) :
    ∀ᵐ x ∂ν, ‖(green α t v - green α (t/4^n) v) x‖ ≤ (n*(6*C))* W x s κ v := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero,div_one,sub_self]
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
    simp [hx]
  | succ n ih =>
    rw [Fourth.split α ht,pow_succ',← div_div,add_sub_assoc]
    filter_upwards [point_shell (hG:=hG) (v:=v) m ht hu,
      ih (by positivity : 0 < t/4) (by linarith),
      Lp.coeFn_add (heat α (t/4) (green α (3*(t/4)) v))
        (green α (t/4) v - green α (t/4/4^n) v)] with x he hg hh
    rw [hh,Pi.add_apply,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add he hg).trans_eq (by ring))

theorem gauge_cost (hw : ∀ᵐ x ∂ν, ‖v x‖ ≤ C*W x s κ u) :
    Fourth.Cost v (C^4*(cost s κ u)^4) := by
  have hi : Integrable (fun x => C^4 * W x s κ u^4) ν := (ci ((W_cts s κ u).pow 4)).const_mul (C^4)
  have he : ∀ᵐ x ∂ν, ‖‖v x‖^4‖ ≤ C^4* W x s κ u^4 := by
    filter_upwards [hw] with x hx
    rw [Real.norm_of_nonneg (by positivity),←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  have hh := hi.mono' ((Lp.stronglyMeasurable v).norm.pow 4).aestronglyMeasurable he
  refine ⟨hh,(integral_mono_ae hh hi (he.mono fun _ hx =>
    (Real.le_norm_self _).trans hx)).trans_eq ?_⟩
  rw [integral_const_mul, cost_pow]

end Critical.Shield.Spatial.Quartic
