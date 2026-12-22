import Critical.AnnulusWeakLimit

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularDenseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000


variable {ι : Type*} {l : Filter ι} [l.NeBot] {K : ℝ} {T : ι → Operator}

variable {S : Set UnitTorusL2}


theorem weak_dense (hb : ∀ᶠ i in l, ‖T i‖ ≤ K) (hs : Dense S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∃ d, Tendsto (fun i => ⟪T i x,y⟫_ℂ) l (𝓝 d)) :
    ∃ D, ‖D‖ ≤ K ∧ weak T l D := by
  have hk : 0 ≤ K := by obtain ⟨i,hi⟩ := hb.exists; exact (norm_nonneg _).trans hi
  have h₀ (x) (hx : x ∈ S) (y) : ∃ d, Tendsto (fun i => ⟪T i x,y⟫_ℂ) l (𝓝 d) := by
    refine extend_limits (f:=fun i y => ⟪T i x,y⟫_ℂ)
      (mul_nonneg hk (norm_nonneg x)) ?_ hs (ht x hx) y
    filter_upwards [hb] with i hi
    intro u v
    rw [dist_eq_norm,dist_eq_norm,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))
  apply weak_exists hb
  intro x y
  refine extend_limits (f:=fun i x => ⟪T i x,y⟫_ℂ)
    (mul_nonneg hk (norm_nonneg y)) ?_ hs (fun u hu => h₀ u hu y) x
  filter_upwards [hb] with i hi
  intro u v
  rw [dist_eq_norm,dist_eq_norm,← inner_sub_left,← map_sub,mul_right_comm K]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))

theorem dense_ext (hs : Dense S) {A B : Operator}
    (ht : ∀ x ∈ S, ∀ y ∈ S, ⟪A x,y⟫_ℂ = ⟪B x,y⟫_ℂ) : A = B := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  have hh (u) (hu : u ∈ S) : ⟪A u,y⟫_ℂ = ⟪B u,y⟫_ℂ :=
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)).closure_subset_iff.mpr
      (show S ⊆ {v | ⟪A u,v⟫_ℂ = ⟪B u,v⟫_ℂ} from fun v hv => ht u hu v hv) (hs y)
  exact (isClosed_eq (A.continuous.inner continuous_const)
    (B.continuous.inner continuous_const)).closure_subset_iff.mpr
    (show S ⊆ {u | ⟪A u,y⟫_ℂ = ⟪B u,y⟫_ℂ} from fun u hu => hh u hu) (hs x)

end Critical.Tangent.Cylindrical
