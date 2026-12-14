import FixedMass.RareHeatLInf
import FixedMass.PhysicalCoarsePeriodicHeatProfile

/-! The diagonal of the limiting mixed heat tensor is a real L² test.
This identifies the diagonal appearing in the coarse log-mgf with the
Hilbert test used by the Riesz selection. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

theorem memLp_rareLinearDiagonal {s t : ℝ} (hs : 0 < s) (u v : EuclideanRealL2) :
    MemLp (fun x ↦ rareEuclideanHeatAtTime s u x*rareEuclideanHeatAtTime t v x) 2 volume := by
  let U := rareEuclideanHeatAtTime s u
  let V := rareEuclideanHeatAtTime t v
  refine ((Lp.memLp V).norm.const_mul (‖u‖/(4*Real.pi*s))).mono'
    ((Lp.memLp U).aestronglyMeasurable.mul (Lp.memLp V).aestronglyMeasurable) ?_
  filter_upwards [ae_rareEuclideanHeatAtTime_norm_le_inverse_time hs u] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def rareLinearDiagonal {s : ℝ} (hs : 0 < s) (t : ℝ) (u v : EuclideanRealL2) :
    EuclideanRealL2 := (memLp_rareLinearDiagonal (t := t) hs u v).toLp _

theorem rareLinearDiagonal_coe {s t : ℝ} (hs : 0 < s) (u v : EuclideanRealL2) :
    ⇑(rareLinearDiagonal hs t u v) =ᵐ[volume]
      fun x ↦ rareEuclideanHeatAtTime s u x*rareEuclideanHeatAtTime t v x :=
  MemLp.coeFn_toLp _

theorem rareLinearDiagonal_inner {s t : ℝ} (hs : 0 < s) (u v h : EuclideanRealL2) :
    ⟪rareLinearDiagonal hs t u v,h⟫_ℝ =
      ∫ x,h x*(rareEuclideanHeatAtTime s u x*rareEuclideanHeatAtTime t v x) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rareLinearDiagonal_coe (t := t) hs u v] with x hx
  rw [hx,RCLike.inner_apply',RCLike.conj_to_real]
  exact mul_comm _ _

theorem rareEuclideanHeatAtTime_coe_eq_coarseProfile {t : ℝ} (ht : 0 < t)
    (u : EuclideanRealL2) (f : Coordinates 4 → ℝ) (hu : ⇑u =ᵐ[volume] f) :
    ⇑(rareEuclideanHeatAtTime t u) =ᵐ[volume] coarseEuclideanHeatProfile t f := by
  rw [rareEuclideanHeatAtTime,dif_pos ht]
  refine (rareEuclideanHeat_coe ht u).trans (.of_forall fun x ↦ ?_)
  exact integral_congr_ae (hu.mono fun y hy ↦
    congrArg (fun z : ℝ ↦ euclideanHeat4 t (x-y)*z) hy)

theorem norm_sq_rareLinearDiagonal_finset_sum {I : Type*} (i : Finset I)
    (a : I → ℝ) (s t : I → ℝ) (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (u v : I → EuclideanRealL2) (f k : I → Coordinates 4 → ℝ)
    (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hv : ∀ j, ⇑(v j) =ᵐ[volume] k j) :
    ‖∑ j ∈ i,a j • rareLinearDiagonal (hs j) (t j) (u j) (v j)‖^2 =
      ∫ x,(∑ j ∈ i,a j*coarseEuclideanHeatProfile (s j) (f j) x*
        coarseEuclideanHeatProfile (t j) (k j) x)^2 := by
  let w (j : I) := a j • rareLinearDiagonal (hs j) (t j) (u j) (v j)
  let p (j : I) (x : Coordinates 4) :=
    a j*coarseEuclideanHeatProfile (s j) (f j) x*coarseEuclideanHeatProfile (t j) (k j) x
  have hW (j : I) : ⇑(w j) =ᵐ[volume] p j := by
    filter_upwards [Lp.coeFn_smul (a j) (rareLinearDiagonal (hs j) (t j) (u j) (v j)),
      rareLinearDiagonal_coe (t := t j) (hs j) (u j) (v j),
      rareEuclideanHeatAtTime_coe_eq_coarseProfile (hs j) (u j) (f j) (hu j),
      rareEuclideanHeatAtTime_coe_eq_coarseProfile (ht j) (v j) (k j) (hv j)] with x hw hx hU hV
    change (w j) x = p j x
    rw [hw,Pi.smul_apply,hx,hU,hV]
    exact (mul_assoc _ _ _).symm
  have hAll : ⇑(∑ j ∈ i,w j) =ᵐ[volume] fun x ↦ ∑ j ∈ i,p j x := by
    classical
    induction i using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (Coordinates 4))))
    | @insert j i hj hi =>
        rw [Finset.sum_insert hj]
        filter_upwards [Lp.coeFn_add (w j) (∑ l ∈ i,w l),hW j,hi] with x hx hw hs
        rw [Finset.sum_insert hj,hx,Pi.add_apply,hw,hs]
  let W := ∑ j ∈ i,w j
  change ‖W‖^2 = ∫ x,(∑ j ∈ i,p j x)^2
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  refine integral_congr_ae (hAll.mono fun x hx ↦ ?_)
  change W x = ∑ j ∈ i,p j x at hx
  change ⟪W x,W x⟫_ℝ = (∑ j ∈ i,p j x)^2
  rw [hx,RCLike.inner_apply',RCLike.conj_to_real,pow_two]

end FixedMass
