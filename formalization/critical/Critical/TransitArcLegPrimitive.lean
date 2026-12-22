import Critical.TransitArcLegObserve

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance legPrimitiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance legPrimitiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance legPrimitiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ : Type} [MeasurableSpace Γ]
variable {a : Fin n → Channel} {k : Γ → RealTorusL2 →ₗᵢ[ℝ] Directions n}


open Shield.Alarm.OffBall LinearFlow.Meter



variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem primitive_info {j : RealTorusL2 →ₗᵢ[ℝ] Directions n}
    {F : Tape a → ℝ} (hf : Measurable F)
    (hi : Integrable (fun z => F (Raw.localField W a j z)^2) ν₀) :
    AEStronglyMeasurable[(rawInfo W univ).space] (Raw.primitive W a j F) ν₀ := by
  letI : MeasurableSpace (Directions n) := borel _
  letI : BorelSpace (Directions n) := ⟨rfl⟩
  let X := Raw.localField W a j
  obtain ⟨V,hV,he⟩ := local_info W a j
  apply info_by_linear
  intro L
  let u := project j (L.adjoint 1)
  have hu : Measurable (scalarSample W u) :=
    (scalarSample_measurable W (show StronglyMeasurable (fun _ : Unit => u) from
        stronglyMeasurable_const)).comp (measurable_const (a:=()).prodMk measurable_id)
  let G (q : Tape a × ((ℕ → Ω) × ℝ)) :=
    F (spinPair (-q.2.2) (q.1,X q.2.1)).1 * scalarSample W u q.2.1
  have hx : Measurable X := (Raw.local_test W a j).measured
  have hg : Measurable G :=
    (hf.comp (spinPair_cont.measurable.comp
      ((measurable_fst.prodMk (hx.comp measurable_snd.fst)).prodMk measurable_snd.snd.neg)).fst).mul
      (hu.comp measurable_snd.fst)
  let f (x : Tape a) := ∫ p, G (x,p) ∂(ν₀).prod Turn.arc
  have hm : Measurable f :=
    (hg.stronglyMeasurable.integral_prod_right' (ν:=(ν₀).prod Turn.arc)).measurable
  refine ⟨f ∘ V,hm.comp hV.measurable,?_⟩
  filter_upwards [he,integralSample_ae W (a:=a) (j:=j) (X:=X) .rfl hf hi L] with z hz ht
  rw [Function.comp_apply,← hz]
  exact ht

end Raw
end Critical.Tangent.Cylindrical
