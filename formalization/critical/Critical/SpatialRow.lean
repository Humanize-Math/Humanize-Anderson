import Critical.SpatialWindow
import Critical.SpatialQuarter

/-! Local control of the normalized quarter kernel costs a single
factor of its local size. Increasing the weight on the output absorbs
the allowed growth of the kernel away from the reference point. -/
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

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {δ γ κ η b K : ℝ} (y : Contact Z δ) (z : Z)
def row (x : UnitTorus) : UnitTorusL2 :=
  (y.S:ℂ) • (heat y.a (y.S/4) ((y.field z).adjoint (y.reducedVector x)))

theorem row_eq (x : UnitTorus) :
    (fun p => ‖row y z x p‖) =ᵐ[ν]
      (fun p => ‖y.rawKernel (le_refl (1/4:ℝ)) z (x,p)‖) := by
  let v := (y.field z).adjoint (y.reducedVector x)
  filter_upwards [quarter_ae y v,Lp.coeFn_smul (y.S:ℂ) (heat y.a (y.S/4) v)]
    with p hp hs
  unfold row
  rw [hs,Pi.smul_apply,smul_eq_mul,← hp,y.quarter_field,norm_mul,norm_mul,
    ← ContinuousLinearMap.adjoint_inner_left,norm_inner_symm]
  rw [ContinuousLinearMap.adjoint_adjoint]

theorem row_action (f : UnitTorusL2) :
    ⇑(slot y z f) =ᵐ[ν] (fun x => ⟪row y z x,f⟫_ℂ) := by
  let L := heat y.a (y.S/4)
  let v := y.field z (L f)
  filter_upwards [quarter_ae y v,Lp.coeFn_smul (y.S:ℂ) (L v)] with x he hh
  change (((y.S:ℂ) • L v : UnitTorusL2) x) = _
  rw [hh,Pi.smul_apply,smul_eq_mul,row,inner_smul_left,Complex.conj_ofReal,heat_symm,
    ContinuousLinearMap.adjoint_inner_left]
  exact congrArg ((y.S:ℂ) * ·) he.symm

def LocalSlot (s b γ K : ℝ) (x : UnitTorus) : Prop :=
  ∀ p q : UnitTorus, ‖y.rawKernel (le_refl (1/4:ℝ)) z (p,q)‖ ≤
    K/s^4*Real.exp (b*(dist x p/s) - γ*(dist p q/s))

theorem radial_growth (hs : 0 < s) (hu : s ≤ 1) (hk : 0 < η) (h : 2*Real.pi*η ≤ γ/2)
    (x p q : UnitTorus) :
    (-radial x s η) q ≤ η + 2*Real.pi*η*(dist x p/s) + γ/2*(dist p q/s) := by
  have he := Contact.radial_left hs hu hk
    (by linarith : 2*Real.pi*η ≤ (4*Real.pi*η)/2) x q
  have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (dist_triangle x p q) hs.le) (by positivity : 0 ≤ 2*Real.pi*η)
  have h₂ := mul_le_mul_of_nonneg_right h (div_nonneg (dist_nonneg : 0 ≤ dist p q) hs.le)
  rw [add_div] at h₁
  linarith only [he,h₁,h₂]

theorem row_bound (hγ : 0 < γ) (hη : 0 < η) (h : 2*Real.pi*η ≤ γ/2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s K b : ℝ}, 0 < s → s ≤ 1 → 0 ≤ K →
      ∀ (y : Contact Z δ) (z : Z) (x : UnitTorus), LocalSlot y z s b γ K x →
      ∀ p, ‖Decay.weight (-radial x s η) (row y z p)‖ ≤
        B/s^2*K*Real.exp ((b + 2*Real.pi*η)*(dist x p/s)) := by
  obtain ⟨B,hB,hb⟩ := weighted_integral (half_pos hγ)
  refine ⟨B*Real.exp η,by positivity,?_⟩
  intro s K b hs hu hK y z x hy p
  let T := K/s^4*Real.exp (η+(b+2*Real.pi*η)*(dist x p/s))
  refine (hb hs (show 0 ≤ T by unfold T; positivity) p _ ?_).trans_eq ?_
  · filter_upwards [row_eq y z p,torusMultiplication_coe
      (unitTorusExponentialWeight (-radial x s η)) (row y z p)] with q hq he
    rw [Decay.weight,he,norm_mul,hq]
    change ‖(Real.exp ((-radial x s η) q):ℂ)‖ * _ ≤ _
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hy p q) (Real.exp_pos _).le).trans ?_
    unfold T
    rw [mul_left_comm,mul_assoc (K/s^4),← Real.exp_add,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [radial_growth hs hu hη h x p q])) (by positivity)
  · unfold T
    rw [Real.exp_add]
    field_simp
    ring

theorem slot_W (hγ : 0 < γ) (hη : 0 < η) (h : 2*Real.pi*η ≤ γ/2)
    (hk : 0 < κ) (he : b + 2*Real.pi*η ≤ κ/3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s K : ℝ}, 0 < s → s ≤ 1 → 0 ≤ K →
      ∀ (y : Contact Z δ) (z : Z) (x : UnitTorus), LocalSlot y z s b γ K x →
      ∀ u, W x s κ (slot y z u) ≤ B*K*W x s η u := by
  obtain ⟨B,hB,hb⟩ := row_bound (Z := Z) (δ := δ) hγ hη h
  obtain ⟨D,hD,hd⟩ := W_window hk
  let c := b+2*Real.pi*η
  refine ⟨D*B,by positivity,?_⟩
  intro s K hs hu hK y z x hy u
  have hw := W_nn x s η u
  have ht : c/s*s ≤ κ/3 := by rw [div_mul_cancel₀ _ hs.ne']; exact he
  refine (hd hs hu ht (by positivity : 0 ≤ B/s^2*K*W x s η u) x _ ?_).trans_eq ?_
  · filter_upwards [row_action y z u] with p hp
    rw [hp]
    have hh := (Contact.inner_weight (radial x s η) (row y z p) u).trans
      (mul_le_mul_of_nonneg_right (hb hs hu hK y z x hy p) hw)
    refine (mul_le_mul_of_nonneg_left hh (window_nn (c/s) x p)).trans_eq ?_
    change window (c/s) x p * (B/s^2*K*Real.exp (c*(dist x p/s))*W x s η u) = _
    rw [← mul_assoc, mul_left_comm,window,← Real.exp_add,
      show -(c/s)*dist x p + c*(dist x p/s) = 0 by ring,Real.exp_zero,mul_one]
  · field_simp
    ring

end Critical.Shield.Spatial
