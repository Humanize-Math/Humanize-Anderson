import Critical.AnnulusWindowSpace
import Critical.AnnulusFreeGlide
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Critical.AnnulusFreeCompleted

/-! Localizing a physical gradient first in the tape and then in its
direction variable. The two restrictions use the same torus ball. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace
local instance whirlShieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 450000

variable {l n : ℕ} [NeZero n] {W : ℝ} {x : UnitTorus}

abbrev aperture (n : ℕ) (W : ℝ) :=
  {u : Cell n // ‖unitScreeningGridCentre n u‖ ≤ W/2}

noncomputable instance aperture.finite : Fintype (aperture n W) := by
  classical
  unfold aperture
  exact inferInstance

theorem aperture_card {b : ℕ} (hw : W ≤ (b:ℝ)/n) :
    (Fintype.card (aperture n W):ℝ) ≤ colours b^2 := by
  obtain ⟨c,hc⟩ := translated (b:=b) (NeZero.pos n)
  have hi : Function.Injective (fun i : aperture n W => c i.val) := by
    intro i j he
    apply Subtype.ext
    by_contra hn
    have hu := hc 0 i.val j.val hn he
    simp only [zero_add,dist_eq_norm] at hu
    exact (not_lt.mpr ((norm_sub_le _ _).trans (by linarith only [i.property,j.property,hw]))) hu
  have hall := Fintype.card_le_of_injective _ hi
  rw [←colours_eq,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hall

theorem aperture_price {θ C : ℝ} (ht : 0 < θ) (hc : 0 < C) :
    ∀ᶠ N in atTop, colours (depth N C)^2 ≤ allowance N θ := by
  have hk := (isLittleO_log_rpow_atTop (show 0 < θ/512 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1/(4*C+3) by positivity))
  filter_upwards [hk,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with N h₁ h₃ hn
  have h₅ : 0 < C*Real.log N := mul_pos hc (by linarith)
  have hc' : (4*C+3)*Real.log N ≤ N^(θ/512) := by
    have hh := (div_le_div_iff₀ (by positivity : 0 < N^(θ/512))
      (show 0 < 4*C+3 by positivity)).mp h₁
    linarith only [hh]
  have hb := Nat.ceil_lt_add_one (show 0 ≤ 2*(C*Real.log N) by positivity)
  have h₆ : (2:ℝ)*depth N C + 1 ≤ N^(θ/512) := by
    unfold depth
    linarith only [hb,hc',h₃]
  unfold colours allowance
  rw [←pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h₆ _).trans_eq ?_
  rw [←Real.rpow_mul_natCast hn.le]
  congr 1;push_cast;ring

theorem aperture_near {i j : Cell n} (h : j-i ∈ Set.range (Subtype.val : aperture n W → Cell n)) :
    dist (tile x j) (tile x i) ≤ W/2 := by
  obtain ⟨a,ha⟩ := h
  have h' : j = i + a.val := by rw [ha];abel
  rw [h', tile,tile,grid_add, ←add_assoc,dist_eq_norm,add_sub_cancel_left]
  exact a.property

theorem aperture_far {i j : Cell n} (h : j-i ∉ Set.range (Subtype.val : aperture n W → Cell n)) :
    Disjoint (closedBall (tile x j) (W/4)) (closedBall (tile x i) (W/4)) := by
  apply Set.disjoint_left.mpr
  intro u hj hi
  have he : dist (tile x j) (tile x i) ≤ W/2 := by
    linarith only [dist_triangle_left (tile x j) (tile x i) u,mem_closedBall.mp hi,mem_closedBall.mp hj]
  have h' : j = i+(j-i) := by abel
  have hu : ‖unitScreeningGridCentre n (j-i)‖ ≤ W/2 := by
    conv at he => lhs;lhs;rhs;rw [h']
    rw [tile,tile,grid_add, ←add_assoc,dist_eq_norm,add_sub_cancel_left] at he
    exact he
  exact h ⟨⟨j-i,hu⟩,rfl⟩

def shutter (l : ℕ) (x : UnitTorus) (R : ℝ) : Cylindrical.Local.Window l :=
  ⟨fun _ => closedBall x R,fun _ => measurableSet_closedBall⟩

def beams (l : ℕ) (x : UnitTorus) (R : ℝ) : Directions l →L[ℝ] Directions l :=
  let p := (shutter l x R).space
  p.subtypeL.comp p.orthogonalProjection

theorem beam_norm (l : ℕ) (x : UnitTorus) (R : ℝ) : ‖beams l x R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  let p := (shutter l x R).space
  exact (p.orthogonalProjection.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) p.orthogonalProjection_norm_le)

theorem beams_zero {u : Directions l} {R : ℝ} {y : UnitTorus}
    (hd : Disjoint (closedBall x R) (closedBall y R))
    (hu : ∀ i, Supported (u i) (closedBall y R)) : beams l x R u = 0 := by
  let p := shutter l x R
  have h : u ∈ p.spaceᗮ := by
    intro v hv
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ => separate (p.mem.mp hv i) (hu i) hd
  change p.space.subtypeL (p.space.orthogonalProjection u) = _
  rw [Submodule.orthogonalProjection_eq_zero_iff.mpr h,map_zero]

end Critical.Tangent.FreeSum
