import Critical.AnnulusWindowSpace

/-! Spatial orthogonal projection in all selected noise levels. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularWindowProjectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}




def oneSlot (i : Fin n) (u : RealTorusL2) : Directions n :=
  (WithLp.equiv 2 _).symm fun j => if i = j then u else 0

theorem oneSlot_apply (i j : Fin n) (u : RealTorusL2) :
    oneSlot i u j = if i = j then u else 0 := rfl

theorem oneSlot_inner (i : Fin n) (u v : RealTorusL2) :
    ⟪oneSlot i u,oneSlot i v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp [oneSlot_apply]
  · intro j _ hj
    simp [oneSlot_apply,hj.symm]
  · simp

theorem oneSlot_norm (i : Fin n) (u : RealTorusL2) : ‖oneSlot i u‖ = ‖u‖ := by
  have hh := oneSlot_inner i u u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

namespace Window
variable {w : Window n}

def OpenSlot (w : Window n) : Prop :=
  ∃ (i : Fin n) (x : UnitTorus) (r : ℝ), 0 < r ∧ ball x r ⊆ w.S i

theorem basis (hw : w.OpenSlot) : Nonempty (HilbertBasis ℕ ℝ w.space) := by
  obtain ⟨i,x,r,hr,hi⟩ := hw
  obtain ⟨v,hv,hs⟩ := supported_sequence x hr
  have hm (j) : oneSlot i (v j) ∈ w.space := by
    refine w.mem.mpr fun k => ?_
    rw [oneSlot_apply]
    split
    · rename_i he
      subst k
      filter_upwards [hs j] with z hz
      exact fun hn => hz (mt (@hi z) hn)
    · filter_upwards [Lp.coeFn_zero (μ:=(volume : Measure UnitTorus)) (E:=ℝ) (p:=2)] with z hz
      exact fun _ => hz
  let f (j : ℕ) : w.space := ⟨_,hm j⟩
  have hh : Orthonormal ℝ f := by
    refine ⟨fun j => (oneSlot_norm i (v j)).trans (hv.norm_eq_one j),fun j k hjk => ?_⟩
    exact (oneSlot_inner i (v j) (v k)).trans (hv.inner_eq_zero hjk)
  letI : SecondCountableTopology w.space :=
    secondCountableTopology_induced w.space (Directions n) Subtype.val
  exact basis_nat hh

def identify (hw : w.OpenSlot) : RealTorusL2 ≃ₗᵢ[ℝ] w.space :=
  (Classical.choice real_basis).repr.trans (Classical.choice (basis hw)).repr.symm

def includeNoise (hw : w.OpenSlot) : RealTorusL2 →ₗᵢ[ℝ] Directions n where
  toLinearMap := w.space.subtype.comp (identify hw).toLinearEquiv.toLinearMap
  norm_map' u := (identify hw).norm_map u

theorem include_mem (hw : w.OpenSlot) (u) : includeNoise hw u ∈ w.space :=
  (identify hw u).property

theorem restrict_eq (hw : w.OpenSlot) (u : Directions n) :
    project (includeNoise hw) u = w.restrict u := by
  let k := includeNoise hw
  let X : w.space := ⟨_,w.inside u⟩
  obtain ⟨v,hv⟩ := (identify hw).surjective X
  have he : k v = w.restrict u := congrArg Subtype.val hv
  rw [← he,project]
  apply congrArg k
  apply ext_inner_left ℝ
  intro t
  have hh := w.orthogonal u (identify hw t)
  change ⟪k t,u-w.restrict u⟫_ℝ = 0 at hh
  rw [← he,inner_sub_right,k.inner_map_map,sub_eq_zero] at hh
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact hh

end Window
end Critical.Tangent.Cylindrical.Local

