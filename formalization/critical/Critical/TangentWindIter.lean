import Critical.TangentFourthProjection
import Critical.TangentWindJet

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Wind
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovWindIterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "X" => PAM4D.Coordinates 4
variable {n p q : ℕ} {a b c r s w : ℝ} {f g : X → ℝ} {Q G : KineticMatrix}

theorem iter_deriv (ds : List I) (k : I) (f : ℝ → I → ℝ) (g : I → ℝ)
    (h : ∀ i, HasDerivAt (fun t => f t i) (g i) s) :
    HasDerivAt (fun t => iter ds (f t) k) (iter ds g k) s := by
  induction ds generalizing f g with
  | nil => exact h k
  | cons d ds ih =>
    exact ih (fun t => diff d (f t)) (diff d g)
      (fun i => (h (i+d)).sub (h i))

theorem frequency_sum (k d : I) :
    periodicFrequency 1 (k+d) = periodicFrequency 1 k + periodicFrequency 1 d := by
  ext i
  simp [periodicFrequency,gridPoint,mul_add]

theorem variation_eq (d : I) (hw : 0 ≤ w) :
    variation (w • periodicFrequency 1 d) = w*cost d := by
  change _ = w * ∑ i, 2 * Real.pi * |(d i:ℝ)|
  rw [variation,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [periodicFrequency,gridPoint,Pi.smul_apply,smul_eq_mul,div_one,abs_mul,
    abs_of_nonneg hw,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem Jets.iterate (ds : List I) (h : Jets ds.length c f) (hw : 0 ≤ w) (x : X) (k : I) :
    |iter ds (fun i => f (x+w • periodicFrequency 1 i)) k| ≤ c*w^ds.length*tariff ds := by
  induction ds generalizing f c x with
  | nil =>
    simp only [iter,List.length_nil,pow_zero,tariff,List.map_nil,List.prod_nil,mul_one]
    exact h _
  | cons d ds ih =>
    let v := w • periodicFrequency 1 d
    obtain ⟨g,hg,hg'⟩ := h v
    let F (t : ℝ) (i : I) := f (x+t • v+w • periodicFrequency 1 i)
    let L (t : ℝ) (i : I) := g (x+t • v+w • periodicFrequency 1 i)
    have hd (t : ℝ) : HasDerivAt (fun z => iter ds (F z) k) (iter ds (L t) k) t := by
      refine iter_deriv ds k F _ (fun i => ?_)
      simp only [F,L,add_right_comm x _ (w • periodicFrequency 1 i)]
      exact hg.along (x+w • periodicFrequency 1 i) t
    have hr : ‖iter ds (F 1) k-iter ds (F 0) k‖ ≤
        (c*variation v*w^ds.length*tariff ds)*‖(1:ℝ)-0‖ :=
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hd z).differentiableAt)
        (fun z _ => by
          rw [(hd z).deriv,Real.norm_eq_abs]
          exact ih hg' (x+z • v)) trivial trivial
    have he : diff d (fun i => f (x+w • periodicFrequency 1 i)) =
        fun i => F 1 i - F 0 i := by
      funext i
      simp only [diff,F,v]
      rw [frequency_sum,smul_add,one_smul,zero_smul,add_zero,← add_assoc,add_right_comm x]
    rw [iter,he,iter_sub]
    rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_one,mul_one] at hr
    refine hr.trans_eq ?_
    rw [List.length_cons,pow_succ,show tariff (d::ds) = cost d*tariff ds from rfl,
      show variation v = w*cost d from variation_eq d hw]
    ring

end Critical.TwoLoop.Return.Difference.Fourth.Wind
