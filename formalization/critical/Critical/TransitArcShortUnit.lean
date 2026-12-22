import Critical.TransitArcReplayNormalize

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShortUnitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcShortUnitSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem short_ball (y : UnitTorus) (hR : 0 < R) :
    ballNorm y (R/4) unitVector ≤ R^2 := by
  let s := Shield.testing (R/4) y
  have hs : s ⊆ Metric.ball y (R/2) :=
    Metric.closedBall_subset_ball (by linarith only [hR])
  have hi : (∫ x in s, ‖unitVector x‖^2) = ∫ _x in s, (1:ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := s) unit_ae] with x hx
    simp only [hx,norm_one,one_pow]
  refine le_of_sq_le_sq ?_ (sq_nonneg _)
  unfold ballNorm
  rw [restrictedTorusL2_norm_sq,hi,setIntegral_const,smul_eq_mul,mul_one]
  exact ((measureReal_mono hs).trans (ball_upper _ (half_pos hR))).trans_eq (by ring)

def LocalUnit (S : Op) (y : UnitTorus) (w H : ℝ) : Prop :=
  ∀ f, Inside f y (2*w) → ‖⟪f,S unitVector⟫_ℂ‖ ≤ w^4*H*‖f‖

theorem LocalUnit.slice_bound (h : LocalUnit S (p.center i) w H) (hw : 0 < w)
    (hh : 0 ≤ H) : ‖slice p i (S unitVector)‖ ≤ w^4*H := by
  rcases eq_or_lt_of_le (norm_nonneg (slice p i (S unitVector))) with he|he
  · exact he.symm.le.trans (by positivity)
  refine le_of_mul_le_mul_right ?_ he
  rw [← sq,norm_sq_eq_re_inner (𝕜 := ℂ),slice_inner]
  exact (Complex.re_le_norm _).trans (h _ (replay_inside hw p i _))

theorem short_unit (hw : 0 < w) (hZ : 0 < Z)
    (hs : Symmetric S) (hb : ‖S‖ ≤ w^2*D) (hr : Rapid S w C κ)
    (hC : C*Real.exp (-(κ*Z)) ≤ w^2)
    (hh : 1+Z^2*D ≤ H) : LocalUnit S y w H := by
  intro f hf
  let g := cut y (Z*w) (S f)
  have he := hr hf (Z*w)
  rw [mul_div_cancel_right₀ _ hw.ne',mul_assoc (w^2) C] at he
  have h₁ : ‖⟪S f-g,unitVector⟫_ℂ‖ ≤ w^2*(w^2)*‖f‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [replay_unit,mul_one]
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) (norm_nonneg _))
  have h₂ : ‖⟪g,unitVector⟫_ℂ‖ ≤ w^2*D*‖f‖*(Z*w)^2 := by
    have hg : ‖g‖ ≤ w^2*D*‖f‖ := (cut_norm _ _ _).trans (S.le_of_opNorm_le hb _)
    exact (inside_inner (cut_inside _ _ _)).trans (mul_le_mul hg
      (short_ball y (mul_pos hZ hw)) (norm_nonneg _) ((norm_nonneg _).trans hg))
  rw [← hs]
  rw [inner_sub_left] at h₁
  have hu := norm_sub_le_norm_sub_add_norm_sub ⟪S f,unitVector⟫_ℂ ⟪g,unitVector⟫_ℂ 0
  rw [sub_zero,sub_zero] at hu
  refine hu.trans ((add_le_add h₁ h₂).trans ?_)
  exact le_trans (le_of_eq (by ring : w^2*w^2*‖f‖+w^2*D*‖f‖*(Z*w)^2 =
    w^4*(1+Z^2*D)*‖f‖)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity)) (norm_nonneg _))

end Critical.LinearFlow.Meter
