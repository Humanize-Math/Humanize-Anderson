import Critical.AnnulusChannel

/-! Extend a calibration direction by zero on independent layers. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance spaceAppendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel


variable {m : ℕ}

private theorem fin_tail_zero (h : n ≤ m) {i : Fin m}
    (hi : i ∉ Set.range (Fin.castLE h)) (v : Directions n) : coord n i.val v = 0 := by
  have hn : ¬ i.val < n := fun hx => hi ⟨⟨i.val,hx⟩,rfl⟩
  rw [coord,dif_neg hn]
  rfl

def appendNoise (h : n ≤ m) : Directions n →ₗᵢ[ℝ] Directions m where
  toFun u := (WithLp.equiv 2 _).symm fun i => coord n i.val u
  map_add' u v := by
    ext i : 1
    exact map_add (coord n i.val) u v
  map_smul' t v := by
    ext i : 1
    exact map_smul (coord n i.val) t v
  norm_map' u := by
    suffices h₁ : ‖u‖^2 = ‖((WithLp.equiv 2 _).symm fun i : Fin m => coord n i.val u : Directions m)‖^2 by
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₁.symm
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine Fintype.sum_of_injective (Fin.castLE h) (fun _ _ h' => Fin.ext (congrArg (fun x : Fin m => x.val) h')) _ _ ?_ ?_
    · intro i hi
      change ‖coord n i.val u‖^2 = 0
      rw [fin_tail_zero h hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    · intro i
      change ‖u i‖^2 = ‖coord n i.val u‖^2
      rw [coord_apply]

theorem appendNoise_coord (h : n ≤ m) (u : Directions n) (i : Fin m) :
    appendNoise h u i = coord n i.val u := rfl

theorem appendNoise_read (h : n ≤ m) (u : Directions n) :
    (joint W m).read (appendNoise h u) =ᵐ[ν₀] (joint W n).read u := by
  have he : ∀ᵐ z ∂ν₀, ∀ i : Fin m, W.evaluate 0 (z i) = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(Gauss.ofWhite (Seed.copy W i)).scalar 0 0] with z hz
    rw [zero_smul,zero_mul] at hz
    exact hz
  filter_upwards [he] with z hz
  symm
  change (∑ i : Fin n, W.evaluate (u i) (z i)) =
    ∑ i : Fin m, W.evaluate (coord n i.val u) (z i)
  refine Fintype.sum_of_injective (Fin.castLE h) (fun _ _ h' => Fin.ext (congrArg (fun x : Fin m => x.val) h')) _ _ ?_ ?_
  · intro i hi
    rw [fin_tail_zero h hi,hz]
  · intro i
    change W.evaluate (u i) (z i) = W.evaluate (coord n i.val u) (z i)
    rw [coord_apply]

end Channel
end Critical.Tangent.Cylindrical
