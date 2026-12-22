import PaperAlignment.ShapeSolveSquare

/-! The three signed initial rows are centered simultaneously, with no
choice of angular primitive or prescribed scalar counterterm. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open Filter Set Topology
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {r : Readings E} {N W R a b : ℝ} {H : E}

structure Entry (r : Readings E) (N W R : ℝ) : Prop where
  width : 0 < W
  radius : 0 < R
  regular : r.m 0 (0,1,0,0) ≠ 0
  scalar : ∀ b H, |b| ≤ W → ‖H‖ ≤ R →
    |r.m 0 (1,0,b,H)| ≤ N*|r.m 0 (0,1,0,0)|
  variance : ∀ a b H, |a| ≤ N → |b| ≤ W → ‖H‖ ≤ R → r.m 0 (1,a,b,H) = 0 →
    |r.b 0 (1,a,b,H)-b| ≤ W/2
  kinetic : ∀ a b H, |a| ≤ N → |b| ≤ W → ‖H‖ ≤ R → r.m 0 (1,a,b,H) = 0 →
    ‖r.z 0 (1,a,b,H)-H‖ ≤ R/2

structure Centered (r : Readings E) (N W R a b : ℝ) (H : E) : Prop where
  scalar : |a| ≤ N
  variance : |b| ≤ W
  kinetic : ‖H‖ ≤ R
  mass : r.m 0 (1,a,b,H) = 0
  noise : r.b 0 (1,a,b,H) = 0
  matrix : r.z 0 (1,a,b,H) = 0

def raw (W R : ℝ) : (ℝ × ℝ × E) →ₗ[ℝ] Velocity E where
  toFun x := (x.1,0,W*x.2.1,R • x.2.2)
  map_add' x y := by simp [mul_add,smul_add]
  map_smul' k x := by simp [mul_left_comm,smul_comm R k]

def lift (r : Readings E) (W R : ℝ) : (ℝ × ℝ × E) →ₗ[ℝ] Velocity E :=
  raw W R + ((r.m 0).comp (raw W R)).smulRight ((-(r.m 0 (0,1,0,0))⁻¹) • (0,1,0,0))

def normalized (r : Readings E) (W R : ℝ) : (ℝ × ℝ × E) →ₗ[ℝ] ℝ × E :=
  (W⁻¹ • ((r.b 0).comp (lift r W R))).prod (R⁻¹ • ((r.z 0).comp (lift r W R)))

theorem lift_eq (r : Readings E) (W R : ℝ) (x : ℝ × E) :
    lift r W R (1,x) =
      (1,-r.m 0 (1,0,W*x.1,R • x.2)/r.m 0 (0,1,0,0),W*x.1,R • x.2) := by
  simp [lift,raw,div_eq_mul_inv]

namespace Entry
variable (h : Entry r N W R)
include h

theorem at_point {x : ℝ × E} (hx : ‖x‖ ≤ 1) :
    ∃ a : ℝ, lift r W R (1,x) = (1,a,W*x.1,R • x.2) ∧ |a| ≤ N ∧
      |W*x.1| ≤ W ∧ ‖R • x.2‖ ≤ R ∧ r.m 0 (1,a,W*x.1,R • x.2) = 0 := by
  have hw : |W*x.1| ≤ W := by
    rw [abs_mul,abs_of_pos h.width]
    exact mul_le_of_le_one_right h.width.le ((norm_fst_le x).trans hx)
  have hr : ‖R • x.2‖ ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.radius]
    exact mul_le_of_le_one_right h.radius.le ((norm_snd_le x).trans hx)
  refine ⟨_,lift_eq r W R x,?_,hw,hr,?_⟩
  · rw [abs_div,abs_neg,div_le_iff₀ (abs_pos.mpr h.regular)]
    exact h.scalar _ _ hw hr
  rw [← lift_eq r W R x,lift,LinearMap.add_apply,map_add,LinearMap.smulRight_apply,
    map_smul,map_smul,LinearMap.comp_apply,smul_eq_mul,smul_eq_mul,neg_mul,
    inv_mul_cancel₀ h.regular]
  ring

theorem unit (x : ℝ × E) (hx : ‖x‖ ≤ 1) :
    ‖normalized r W R (1,x) - x‖ ≤ 1/2 := by
  obtain ⟨a,he,ha,hb,hH,hm⟩ := h.at_point hx
  change ‖(W⁻¹ * r.b 0 (lift r W R (1,x)),R⁻¹ • r.z 0 (lift r W R (1,x))) - x‖ ≤ 1/2
  rw [he,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ ?_
  · change |W⁻¹ * r.b 0 (1,a,W*x.1,R • x.2)-x.1| ≤ _
    rw [show W⁻¹ * r.b 0 (1,a,W*x.1,R • x.2)-x.1 =
      W⁻¹ * (r.b 0 (1,a,W*x.1,R • x.2)-W*x.1) by rw [mul_sub,inv_mul_cancel_left₀ h.width.ne'],
      abs_mul,abs_of_pos (inv_pos.mpr h.width),inv_mul_le_iff₀ h.width]
    linarith only [h.variance _ _ _ ha hb hH hm]
  change ‖R⁻¹ • r.z 0 (1,a,W*x.1,R • x.2)-x.2‖ ≤ _
  rw [show R⁻¹ • r.z 0 (1,a,W*x.1,R • x.2)-x.2 =
    R⁻¹ • (r.z 0 (1,a,W*x.1,R • x.2)-R • x.2) by rw [smul_sub,inv_smul_smul₀ h.radius.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.radius),inv_mul_le_iff₀ h.radius]
  linarith only [h.kinetic _ _ _ ha hb hH hm]

theorem solve [FiniteDimensional ℝ E] : ∃ a b H, Centered r N W R a b H := by
  obtain ⟨x,hx,he,_⟩ := square (normalized r W R) h.unit
  obtain ⟨a,hx',ha,hb,hH,hm⟩ := h.at_point he.le
  change (W⁻¹ • r.b 0 (lift r W R (1,x)),R⁻¹ • r.z 0 (lift r W R (1,x))) = 0 at hx
  rw [hx'] at hx
  have hv : W⁻¹ • r.b 0 (1,a,W*x.1,R • x.2) = 0 := congrArg Prod.fst hx
  have hk : R⁻¹ • r.z 0 (1,a,W*x.1,R • x.2) = 0 := congrArg Prod.snd hx
  exact ⟨a,W*x.1,R • x.2,ha,hb,hH,hm,
    (smul_eq_zero.mp hv).resolve_left (inv_ne_zero h.width.ne'),
    (smul_eq_zero.mp hk).resolve_left (inv_ne_zero h.radius.ne')⟩

end Entry
end Critical.Tangent.Match.ShapeSolve
