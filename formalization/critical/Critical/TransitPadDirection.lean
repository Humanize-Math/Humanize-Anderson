import Critical.AnnulusGrid
import Critical.AnnulusAtlasProjection

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance transitPadDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Channel Local
open Metric

namespace Pad

local instance TransitPadDirectionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance TransitPadDirectionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {m : ℕ} (h : m ≤ n)

def index (i : Fin m) : Fin n := Fin.castLE h i

theorem index_inj : Function.Injective (index h) :=
  fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)

def down : Directions n →L[ℝ] Directions m where
  toFun := fun u => (WithLp.equiv 2 _).symm fun i => u (index h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    change Continuous (fun u : Directions n => fun i : Fin m => u (index h i))
    exact continuous_pi fun i => (PiLp.proj 2 (fun _ : Fin n => RealTorusL2) (index h i) : Directions n →L[ℝ] RealTorusL2).continuous

theorem down_apply (u : Directions n) (i : Fin m) : down h u i = u (index h i) := rfl

theorem inner_one (u : Directions n) (i : Fin n) (v : RealTorusL2) :
    ⟪oneSlot i v,u⟫_ℝ = ⟪v,u i⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single i]
  · simp [oneSlot_apply]
  · intro j _ hj
    simp [oneSlot_apply,hj.symm]
  · simp

theorem down_one (i : Fin m) (v : RealTorusL2) :
    down h (oneSlot (index h i) v) = oneSlot i v := by
  apply PiLp.ext
  intro j
  simp only [down_apply,oneSlot_apply,(index_inj h).eq_iff]

theorem down_later (j : Fin n) (hj : m ≤ j.val) (v : RealTorusL2) :
    down h (oneSlot j v) = 0 := by
  apply PiLp.ext
  intro i
  have hh : j ≠ index h i := fun e => not_le.mpr i.isLt (hj.trans_eq (congrArg Fin.val e))
  exact if_neg hh

theorem up_early (u : Directions m) (i : Fin m) :
    (down h).adjoint u (index h i) = u i := by
  apply ext_inner_left ℝ
  intro v
  rw [← inner_one,ContinuousLinearMap.adjoint_inner_right,down_one,inner_one]

theorem up_later (u : Directions m) (j : Fin n) (hj : m ≤ j.val) :
    (down h).adjoint u j = 0 := by
  apply ext_inner_left ℝ
  intro v
  rw [← inner_one,ContinuousLinearMap.adjoint_inner_right,down_later h j hj,inner_zero_left,
    inner_zero_right]

theorem up_test {k l : ℕ} (hl : k ≤ l) (x : UnitTorus) (s : ℝ) :
    (down (Nat.succ_le_succ hl)).adjoint (Local.test k x s) = Local.test l x s := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm,real_inner_comm _ u]
  unfold Local.test
  rw [inner_one,inner_one]
  rfl

theorem sample (u : Directions m) :
    scalarSample W ((down h).adjoint u) =ᵐ[ν₀] scalarSample W u := by
  have he (i : Fin n) : ∀ᵐ z ∂ν₀, W.evaluate 0 (z i) = 0 := by
    simpa using (Gauss.ofWhite (Seed.copy W i)).scalar 0 (0:RealTorusL2)
  filter_upwards [scalarSample_ae W ((down h).adjoint u),scalarSample_ae W u,
    ae_all_iff.mpr he] with z h₁ h₂ h₃
  rw [h₁,h₂]
  let e : Fin m ↪ Fin n := ⟨index h,index_inj h⟩
  let f (i : Fin n) := W.evaluate ((down h).adjoint u i) (z i)
  change (∑ i, f i) = ∑ i, W.evaluate (u i) (z i)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f:=f) ?_,Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change W.evaluate ((down h).adjoint u (index h i)) (z i) = _
    rw [up_early]
  intro j _ hj
  have hh : m ≤ j.val := by
    by_contra! h'
    exact hj (Finset.mem_map.mpr ⟨⟨j,h'⟩,Finset.mem_univ _,rfl⟩)
  unfold f
  rw [up_later h u j hh,h₃ j]

end Pad
end Critical.Tangent.Cylindrical
