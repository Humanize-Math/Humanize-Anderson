import Critical.AlarmMassBase
import Critical.AlarmMassSlices
import FixedMass.RareMarkedTorusCellSchur

/-! A first moment of the off-diagonal Green bounds on the disjoint
physical cells controls the inverse commutator for every anisotropic
matrix in the compact parameter set. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


open Modes Seed Set Mass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace HalfMask

private theorem affine_mul_exp_neg_le {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    (2+x)*Real.exp (-γ*x) ≤ (2+2/γ)*Real.exp (-(γ/2)*x) := by
  have h := Real.add_one_le_exp ((γ/2)*x)
  have h₁ : 1 ≤ Real.exp ((γ/2)*x) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (half_pos hγ).le hx)
  have h₂ : x ≤ (2/γ)*Real.exp ((γ/2)*x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    linarith only [h]
  have hA := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)) h₂
  rw [mul_one,← add_mul] at hA
  have hB := mul_le_mul_of_nonneg_right hA (Real.exp_pos (-γ*x)).le
  rw [mul_assoc,← Real.exp_add,show (γ/2)*x+ -γ*x = -(γ/2)*x by ring] at hB
  exact hB

def price (δ κ : ℝ) :=
  localGreen δ κ 1 * (2+2/(2*κ/3)) * packing ((2*κ/3)/2)

theorem price_pos {δ κ : ℝ} (hd : 0 < δ) (hk : 0 < κ) : 0 ≤ price δ κ := by
  unfold price
  exact mul_nonneg (mul_nonneg (green_nonneg hd _ _) (by positivity))
    (tsum_nonneg fun _ => by unfold Mass.shell; positivity)

theorem inverse_comm {w δ κ : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p : Medium a d (w^2) δ} (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (χ : C(UnitTorus,ℝ)) {r : ℝ} (hr : 0 < r)
    (hl : ∀ x y, |χ x - χ y| ≤ r*dist x y) :
    ‖Screen.multiplication χ*p.step.R - p.step.R*Screen.multiplication χ‖ ≤
      price δ κ * r * w^3 := by
  let b := (cover hw).some
  let Q := site b
  let γ := 2*κ/3
  have hγ : 0 < γ := by unfold γ; positivity
  let A := localGreen δ κ 1
  have hA : 0 ≤ A := green_nonneg hd _ _
  let Y : C(UnitTorus,ℂ) := ⟨fun x => (χ x:ℂ),Complex.continuous_ofReal.comp χ.continuous⟩
  have hY : LipschitzWith ⟨r,hr.le⟩ Y := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    change dist (χ x:ℂ) (χ y:ℂ) ≤ r * dist x y
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hl x y
  have hQ (i) : MeasurableSet (Q i) := site_meas b i
  have hAll : ⋃ i, Q i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨b.label x,rfl⟩
  have hDisj : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij ((show b.label x = i from hi).symm.trans hj)
  have hSub (i) : Q i ⊆ Metric.closedBall (b.center i) w := fun _ h => site_radius b i h
  let P i := rareTorusCellProjection (Q i) (hQ i)
  have he (i) (u) : P i u = slice b i u := rareTorusCellProjection_eq_restrict _ _ _
  let q (i j : Fin b.n) := w^2*A*Real.exp (-γ*(dist (b.center i) (b.center j)/w))
  have hBlock (i j : Fin b.n) : ‖P i*p.step.R*P j‖ ≤ q i j := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold q; positivity) fun u => ?_
    have h := screen_off hw hu hd hk ht (slice_inside b j u) (b.center i) 1
    rw [one_mul] at h
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,he,he]
    exact (slice_ball b i _).trans (h.trans
      (mul_le_mul_of_nonneg_left (slice_norm b j u) (by positivity)))
  have hRow (i : Fin b.n) :
      (∑ j,(2+dist (b.center i) (b.center j)/w)*q i j) ≤ price δ κ*w^2 := by
    have hBound (j : Fin b.n) : (2+dist (b.center i) (b.center j)/w)*q i j ≤
        w^2*A*(2+2/γ)*Real.exp (-(γ/2)*(dist (b.center i) (b.center j)/w)) := by
      have h := mul_le_mul_of_nonneg_left (affine_mul_exp_neg_le hγ
        (div_nonneg (dist_nonneg : 0 ≤ dist (b.center i) (b.center j)) hw.le))
        (mul_nonneg (sq_nonneg w) hA)
      unfold q
      linarith only [h]
    refine (Finset.sum_le_sum fun j _ => hBound j).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (decay_sum b hw hu (half_pos hγ) (b.center i))
      (by positivity)).trans_eq (by unfold price A γ; ring)
  have hCol (j : Fin b.n) :
      (∑ i,(2+dist (b.center i) (b.center j)/w)*q i j) ≤ price δ κ*w^2 := by
    have hEq (i : Fin b.n) : (2+dist (b.center i) (b.center j)/w)*q i j =
        (2+dist (b.center j) (b.center i)/w)*q j i := by
      simp only [q,dist_comm (b.center i) (b.center j)]
    simpa only [hEq] using hRow j
  exact (rareTorus_commutator_le_of_cells Q hQ hAll hDisj b.center hw hSub Y _ hY p.step.R q
    (mul_nonneg (price_pos hd hk) (sq_nonneg w)) hBlock hRow hCol).trans_eq
      (by change r*w*(price δ κ*w^2) = _; ring)

end HalfMask
end Critical.Shield.Alarm
