import Critical.AnnulusTube
import Critical.AnnulusFreeTile
import Critical.AnnulusFreeCalibration

/-! The sum of the normalized grid cells is exactly the constant white noise direction. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open Metric MeasureTheory PAM4D FixedMass Set Filter Cylindrical Cylindrical.Local Cylindrical.Channel
open scoped ENNReal FixedMass
local instance whirlFlatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "μ" => (volume : Measure UnitTorus)
variable {n : ℕ} [NeZero n]

private theorem cell_sum {ι : Type} (I : Finset ι) (V : ι → RealTorusL2) :
    ∀ᵐ y ∂μ, (∑ i ∈ I, V i) y = ∑ i ∈ I, V i y := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (V i) (∑ j ∈ s, V j),ih] with y hy hy'
      rw [hy,Pi.add_apply,hy',Finset.sum_insert hi]

theorem whole_cell (n : ℕ) [NeZero n] (x : UnitTorus) :
    (∑ i : Cell n, probeCell (ball (tile x i) ((1/(n:ℝ))/2)) measurableSet_ball) =
      probeCell univ MeasurableSet.univ := by
  let S (i : Cell n) := ball (tile x i) ((1/(n:ℝ))/2)
  let V (i : Cell n) := probeCell (S i) measurableSet_ball
  have he (i) : ∀ᵐ y ∂μ, V i y = (S i).indicator (fun _ => (1:ℝ)) y :=
    probeCell_ae _ _
  apply Lp.ext
  filter_upwards [cell_sum Finset.univ V,ae_all_iff.mpr he,
    probeCell_ae univ MeasurableSet.univ,cells_ae (n:=n) x] with y h h₁ h₂ h₃
  obtain ⟨i,hi⟩ := h₃
  change (∑ k, V k) y = _
  rw [h,h₂,indicator_of_mem (Set.mem_univ _),Finset.sum_eq_single i]
  · rw [h₁, indicator_of_mem hi]
  · intro j _ hj
    have hh : Disjoint (S i) (S j) :=
      ball_disjoint_ball ((le_of_eq (add_halves _)).trans (tile_far x i j hj.symm))
    rw [h₁, indicator_of_not_mem (Set.disjoint_left.mp hh hi)]
  · simp

theorem basis_total (k : ℕ) (x : UnitTorus) :
    scale n • (∑ i : Cell n, Local.test k (tile x i) (n:ℝ)⁻¹) =
      oneSlot (0:Fin (k+1)) (probeCell univ MeasurableSet.univ) := by
  let L : RealTorusL2 →ₗ[ℝ] Directions (k+1) :=
    { toFun := oneSlot 0
      map_add' := by
        intro u v
        ext i : 1
        simp only [oneSlot_apply,PiLp.add_apply]
        split <;> simp
      map_smul' := by
        intro c u
        ext i : 1
        simp only [RingHom.id_apply,oneSlot_apply,PiLp.smul_apply]
        split <;> simp }
  let r := 1/(n:ℝ)
  let V (i : Cell n) := probeCell (ball (tile x i) (r/2)) measurableSet_ball
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast NeZero.pos n)
  have he (i : Cell n) : Local.test k (tile x i) (n:ℝ)⁻¹ = L ((r^2)⁻¹ • V i) := by
    rw [←one_div,Local.test,normalizedCell,normalized _ hr hu]
    rfl
  simp_rw [he]
  rw [← map_sum,←Finset.smul_sum,←map_smul]
  change L (r^2 • ((r^2)⁻¹ • ∑ i, V i)) = _
  rw [smul_smul,mul_inv_cancel₀ (sq_pos_of_pos hr).ne',one_smul]
  exact congrArg L (whole_cell n x)

end Critical.Tangent.FreeSum
