import PaperAlignment.CommonPhiLaw

/-! A radial cutoff in the Euclidean metric of the flat four-torus.
Here t = w². The product metric used by Lean is the maximum metric,
so the inner cube used for the tail estimate has radius w/40. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiRadialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}


def radiusSq (z : UnitTorus) := ∑ j : Fin 4, dist (z j) 0 ^ 2

def radial (t : ℝ) (z : UnitTorus) :=
  Real.smoothTransition ((t/100 - radiusSq z)/(3*t/400))

theorem radial_continuous (t : ℝ) : Continuous (radial t) := by
  apply (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).continuous.comp
  unfold radiusSq
  fun_prop

theorem radial_range (t : ℝ) (z : UnitTorus) : radial t z ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem radial_inner (ht : 0 < t) (z : UnitTorus) (h : radiusSq z ≤ t/400) :
    radial t z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem radial_outer (ht : 0 < t) (z : UnitTorus) (h : t/100 ≤ radiusSq z) :
    radial t z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity)

theorem radial_neg (t : ℝ) (z : UnitTorus) : radial t (-z) = radial t z := by
  simp [radial,radiusSq,dist_eq_norm]

theorem radial_support (ht : 0 < t) (z : UnitTorus) (h : Real.sqrt t/10 ≤ dist z 0) :
    radial t z = 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, Real.sqrt t/10 ≤ dist (z i) 0 := by
    by_contra! hh
    exact (not_lt_of_ge h) ((dist_pi_lt_iff (by positivity)).mpr hh)
  apply radial_outer ht
  have he : t/100 ≤ dist (z i) 0 ^2 := by
    have := pow_le_pow_left₀ (by positivity) hi 2
    rw [div_pow,Real.sq_sqrt ht.le] at this
    norm_num only [show (10:ℝ)^2=100 by norm_num] at this
    exact this
  exact he.trans (Finset.single_le_sum (f:=fun i => dist (z i) 0 ^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

def weight (t : ℝ) (x : X) := radial t (torusProjection4 1 x)

theorem weight_continuous (t : ℝ) : Continuous (weight t) := by
  refine (radial_continuous t).comp ?_
  unfold torusProjection4
  fun_prop

theorem weight_one (ht : 0 < t) (hu : t ≤ 1) (x : X)
    (hx : ∀ i, ‖x i‖ ≤ Real.sqrt t/40) : weight t x = 1 := by
  apply radial_inner ht
  have hs : Real.sqrt t ≤ 1 := (Real.sqrt_le_one.mpr hu)
  have he (j : Fin 4) : dist (torusProjection4 1 x j) 0 ^2 ≤ t/1600 := by
    have hu := hx j
    rw [Real.norm_eq_abs] at hu
    change dist (x j : AddCircle (1:ℝ)) 0 ^2 ≤ _
    rw [dist_zero_right,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
      (by rw [abs_one];linarith only [hu,hs])]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [div_pow,Real.sq_sqrt ht.le] at hh
    norm_num only [show (40:ℝ)^2=1600 by norm_num] at hh
    exact hh
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => he j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

#print axioms weight_one
end Critical.Shield.Prescribed.Phi
