import Critical.AnnulusFreeMatched
import Critical.AnnulusFreeShutter
import Critical.AnnulusTube

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace
local instance whirlRotateDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 470000

variable {l : ℕ}

def shiftChannels (x : UnitTorus) (u : Directions l) : Directions l :=
  (WithLp.equiv 2 _).symm fun i => shiftNoise x (u i)

def shiftBundle (l : ℕ) (x : UnitTorus) : Directions l ≃ₗᵢ[ℝ] Directions l where
  toLinearEquiv :=
    { toFun := shiftChannels x
      invFun := shiftChannels (-x)
      left_inv := fun u => by
        ext i : 1
        exact (show shiftNoise (-x) (shiftNoise x (u i)) = _ by
          simpa only [neg_neg] using shift_noise_cancel (-x) (u i))
      right_inv := fun u => by
        ext i : 1
        exact shift_noise_cancel x (u i)
      map_add' := fun u v => by
        ext i : 1
        exact map_add (shiftNoise x) (u i) (v i)
      map_smul' := fun c u => by
        ext i : 1
        exact map_smul (shiftNoise x) c (u i) }
  norm_map' u := by
    change ‖shiftChannels x u‖ = ‖u‖
    have hh : ⟪shiftChannels x u,shiftChannels x u⟫_ℝ = ⟪u,u⟫_ℝ := by
      rw [PiLp.inner_apply,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ =>
        (shiftNoise x).inner_map_map (u i) (u i)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    nlinarith only [hh,norm_nonneg (shiftChannels x u),norm_nonneg u]

theorem bundle_coord (u : Directions l) (x : UnitTorus) (i : ℕ) :
    coord l i (shiftBundle l x u) = shiftNoise x (coord l i u) := by
  by_cases hi : i < l
  · rw [coord,dif_pos hi]
    rfl
  simp only [coord,dif_neg hi,ContinuousLinearMap.zero_apply,map_zero]


theorem shifted_distance (x p y : UnitTorus) : dist (y-x) p = dist y (p+x) := by
  rw [dist_eq_norm,dist_eq_norm]
  congr 1
  abel

theorem translated_cut {x : UnitTorus} (u : RealTorusL2)
    {U V : Set UnitTorus} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (ht : ∀ y, y-x ∈ U ↔ y ∈ V) :
    shiftNoise x (cut U hu u) = cut V hv (shiftNoise x u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (cut U hu u) (shift_preserves x),
    (shift_preserves x).quasiMeasurePreserving.ae (cut_ae U hu u),
    Lp.coeFn_compMeasurePreserving u (shift_preserves x),
    cut_ae V hv (shiftNoise x u)] with y h₁ h₂ h₃ h₄
  have he : shiftNoise x (cut U hu u) y = U.indicator u (y-x) := h₁.trans h₂
  rw [he,h₄]
  by_cases h : y-x ∈ U
  · rw [indicator_of_mem h,indicator_of_mem ((ht y).mp h)]
    exact h₃.symm
  rw [indicator_of_not_mem h,indicator_of_not_mem (mt (ht y).mpr h)]

theorem shift_tube {n : ℕ} (j : ℕ) (p x : UnitTorus) {R : ℝ} (hr : 0 < R)
    (u : Directions (n+1)) :
    shiftBundle (n+1) x (project (Local.region n j p hr) u) =
      project (Local.region n j (p+x) hr) (shiftBundle (n+1) x u) := by
  rw [Local.region,Local.region,Window.restrict_eq,Window.restrict_eq]
  ext i : 1
  refine translated_cut (x:=x) (u i) ((tube n j p R).measured i)
    ((tube n j (p+x) R).measured i) ?_
  intro y
  simp only [tube]
  split <;> simp only [mem_ball,shifted_distance,mem_empty_iff_false]

private theorem beams_restrict (p : UnitTorus) (R : ℝ) (u : Directions l) :
    beams l p R u = (shutter l p R).restrict u := by
  let w := shutter l p R
  change (w.space.orthogonalProjection u : Directions l) = _
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (w.inside u)
  exact fun v hv => w.orthogonal u ⟨v,hv⟩

theorem translated_beams (p x : UnitTorus) (R : ℝ) (u : Directions l) :
    shiftBundle l x (beams l p R u) = beams l (p+x) R (shiftBundle l x u) := by
  rw [beams_restrict,beams_restrict]
  ext i : 1
  refine translated_cut (x:=x) (u i) ((shutter l p R).measured i)
    ((shutter l (p+x) R).measured i) ?_
  intro y
  simp only [shutter,mem_closedBall,shifted_distance]

theorem translated_basis (l : ℕ) (p x : UnitTorus) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    shiftBundle (l+1) x (Local.test l p r) = Local.test l (p+x) r := by
  have hh : shiftNoise x (probeCell (ball p (r/2)) measurableSet_ball) =
      probeCell (ball (p+x) (r/2)) measurableSet_ball := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (probeCell (ball p (r/2)) measurableSet_ball) (shift_preserves x),
      (shift_preserves x).quasiMeasurePreserving.ae (probeCell_ae (ball p (r/2)) measurableSet_ball),
      probeCell_ae (ball (p+x) (r/2)) measurableSet_ball] with y h₁ h₂ h₃
    refine (h₁.trans h₂).trans (Eq.trans ?_ h₃.symm)
    change (ball p (r/2)).indicator _ (y-x) = _
    simp only [indicator,mem_ball,shifted_distance]
  rw [Local.test,Local.test,normalizedCell,normalizedCell,normalized _ hr hu,normalized _ hr hu]
  ext i : 1
  change shiftNoise x (oneSlot _ _ i) = _
  rw [oneSlot_apply,oneSlot_apply]
  split
  · rw [map_smul,hh]
  rw [map_zero]

end Critical.Tangent.FreeSum
