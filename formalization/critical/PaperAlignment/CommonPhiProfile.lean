import PaperAlignment.CommonPhiDistance

/-! The two-step positive majorant bounds the moment of every masked
pair. The bound is 64σ independently of the mask. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiProfileFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

variable (hG : matrixCube G (1/8)) (hσ : 0 < σ)
abbrev profile (G : KineticMatrix) (σ : ℝ) (x : UnitTorus) := ‖density G σ x‖

def pair (G : KineticMatrix) (σ : ℝ) (x y : UnitTorus) :=
  ∫ u : UnitTorus, profile G σ (x-u) * profile G σ (y-u)

theorem pair_swap (x y : UnitTorus) : pair G σ y x = pair G σ x y := by
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_comm]

include hG hσ

theorem profile_continuous : Continuous (profile G σ) := (density_continuous hG hσ).norm

theorem profile_bound (u : UnitTorus) :
    (∫ y : UnitTorus, profile G σ (y-u) * dist y u ^ 2) ≤ 16*σ := by
  simp_rw [dist_eq_norm]
  rw [integral_sub_right_eq_self (fun z => profile G σ z*‖z‖^2) u]
  exact density_second hG hσ

theorem profile_step (x u : UnitTorus) :
    (∫ y : UnitTorus, profile G σ (y-u)*dist x y^2) ≤
      2*dist x u^2 + 32*σ := by
  have hc : Continuous (fun y : UnitTorus => profile G σ (y-u)) :=
    (profile_continuous hG hσ).comp (continuous_id.sub continuous_const)
  have hi : Integrable (fun y : UnitTorus => profile G σ (y-u)*(2*dist x u^2)) :=
    (hc.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y : UnitTorus => profile G σ (y-u)*dist y u^2 * 2) :=
    ((hc.mul ((continuous_id.dist continuous_const).pow 2)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk (y : UnitTorus) : profile G σ (y-u)*dist x y^2 ≤
      profile G σ (y-u)*(2*dist x u^2) + profile G σ (y-u)*dist y u^2 * 2 := by
    rw [mul_assoc (profile G σ (y-u)) (dist y u^2),← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hh := pow_le_pow_left₀ dist_nonneg (dist_triangle x u y) 2
    rw [dist_comm u y] at hh
    nlinarith only [hh,sq_nonneg (dist x u - dist y u)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (hi.add hj) (.of_forall hk)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_mul_const,integral_mul_const,
    integral_sub_right_eq_self (profile G σ),show (∫ z, profile G σ z) = 1 from density_mass hG hσ]
  linarith only [profile_bound hG hσ u]

theorem pair_moment (x : UnitTorus) :
    (∫ y : UnitTorus, pair G σ x y*dist x y^2) ≤ 64*σ := by
  letI : (volume : Measure UnitTorus).IsNegInvariant := ⟨measurePreserving_unitTorus_neg.map_eq⟩
  let D := profile G σ
  have hc : Continuous D := profile_continuous hG hσ
  let F (y u : UnitTorus) := D (x-u) * D (y-u) * dist x y^2
  have hf : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hi := hf.integrable_of_hasCompactSupport
    (μ:=(volume : Measure UnitTorus).prod volume) (HasCompactSupport.of_compactSpace _)
  have he (y) : pair G σ x y * dist x y^2 = ∫ u, F y u := (integral_mul_const _ _).symm
  simp_rw [he]
  rw [integral_integral_swap hi]
  have hu : Continuous (fun u : UnitTorus => D (x-u)) := hc.comp (continuous_const.sub continuous_id)
  have ha : Integrable (fun u : UnitTorus => 2 * (D (x-u)*dist x u^2)) :=
    (continuous_const.mul (hu.mul ((continuous_const.dist continuous_id).pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (fun u : UnitTorus => D (x-u)*(32*σ)) :=
    (hu.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (u) : (∫ y, F y u) ≤ 2*(D (x-u)*dist x u^2) + D (x-u)*(32*σ) := by
    simp only [F,mul_assoc]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (profile_step hG hσ x u)
      (show 0 ≤ D (x-u) from norm_nonneg _)).trans_eq (by ring)
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => mul_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)) (ha.add hb)
    (.of_forall hg)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ha hb,integral_const_mul,integral_mul_const,
    integral_sub_left_eq_self D volume x,show (∫ z, D z) = 1 from density_mass hG hσ]
  simp_rw [dist_eq_norm]
  rw [integral_sub_left_eq_self (fun z => D z*‖z‖^2) volume x]
  have hs : (∫ z, D z*‖z‖^2) ≤ 16*σ := density_second hG hσ
  linarith only [hs]

#print axioms pair_moment
end Critical.Shield.Prescribed.Phi
