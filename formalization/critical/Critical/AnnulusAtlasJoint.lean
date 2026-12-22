import Critical.AnnulusAtlasTape

/-! A lossless, square integrable record of an unsmoothed Gaussian channel. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularAtlasJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel



local instance annularAtlasJointSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularAtlasJointBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

abbrev Tape (a : Fin n → Channel) := Bundle a × Source n

variable (a : Fin n → Channel)
def full (z : ℕ → Ω) : Tape a := (record W a z,source W n z)
def fullShift := (Channel.inject a).prod (input n)

theorem full_measurable : Measurable (full W a) :=
  (record_measurable W a).prodMk (source_measurable W n)

theorem full_test : (joint W n).Test (full W a) (fullShift a) := by
  refine ⟨full_measurable W a,fun L => ?_⟩
  let l := L.comp (ContinuousLinearMap.inl ℝ (Bundle a) (Source n))
  let r := L.comp (ContinuousLinearMap.inr ℝ (Bundle a) (Source n))
  have hL (x : Bundle a) (u : Source n) : L (x,u) = l x + r u := by
    change L (x,u) = L (x,0) + L (0,u)
    rw [← map_add]
    simp
  have he : probe (fullShift a) L = probe (Channel.inject a) l + probe (input n) r := by
    apply ext_inner_left ℝ
    intro x
    rw [inner_add_right,probe_eval,probe_eval,probe_eval]
    exact hL _ _
  rw [he]
  filter_upwards [(Channel.test W a).linear l,(Raw.test W n).linear r,
    (joint W n).linear (probe (Channel.inject a) l) (probe (input n) r)] with z hz ht hu
  rw [hu,hz,ht]
  exact (hL _ _).symm

theorem full_square : MemLp (full W a) 2 ν₀ := by
  have hi := (square_record W a).norm.add (square_source W n).norm
  refine hi.mono' (full_measurable W a).aestronglyMeasurable ?_
  filter_upwards with z
  rw [full,Prod.norm_def,Pi.add_apply]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

variable (k : RealTorusL2 →ₗᵢ[ℝ] Directions n)

def localField := ((full_test W a).localize (full_square W a) k).choose

theorem local_square : MemLp (localField W a k) 2 ν₀ :=
  ((full_test W a).localize (full_square W a) k).choose_spec.1

theorem local_test : (joint W n).Test (localField W a k)
    (((fullShift a).comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint) :=
  ((full_test W a).localize (full_square W a) k).choose_spec.2

def localizedSlot {v : Directions n} (hv : ‖v‖ = 1) (hk : ∀ u, ⟪k u,v⟫_ℝ = 0) :
    Projection (joint W n) (record W a) (Channel.inject a) v k
      (localField W a k) ((fullShift a).comp k.toContinuousLinearMap) where
  test := Channel.test W a
  localTest := local_test W a k
  norm := hv
  orthogonal := hk
  F := ContinuousLinearMap.fst ℝ _ _
  directions _ := rfl

end Raw
end Critical.Tangent.Cylindrical

