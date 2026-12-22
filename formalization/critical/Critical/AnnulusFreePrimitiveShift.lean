import Critical.AnnulusFreeJointSpin

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace Set Filter
open scoped ScoreNoise FixedMass ContinuousMap
local instance whirlPrimitiveShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPrimitiveShiftMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlPrimitiveShiftBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000
open Cylindrical Cylindrical.Channel

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {l : ℕ} {a : Fin l → Channel}
  {j k : RealTorusL2 →ₗᵢ[ℝ] Directions l}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Coupling
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))

private theorem pushed_integral {Y : Type} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {g : Y → ℕ → Ω}
    (h : MeasurePreserving g ν (ν₀)) (X : (ℕ → Ω) → Raw.Tape a) (hm : Measurable X)
    (F : Raw.Tape a → ℝ) (hf : Measurable F) (u : Directions l) (z : ℕ → Ω) :
    Raw.integralSample W X F u z =
      ∫ p, F (spinPair (-p.2) (X z,X (g p.1))).1 * scalarSample W u (g p.1) ∂ν.prod Turn.arc := by
  let v (p : (ℕ → Ω) × ℝ) := F (spinPair (-p.2) (X z,X p.1)).1 * scalarSample W u p.1
  have hn : Measurable (scalarSample W u) :=
    (scalarSample_measurable W (F:=fun _ : ℝ => u) stronglyMeasurable_const).comp
      (f:=fun z : ℕ → Ω => ((0:ℝ),z)) (measurable_const.prodMk measurable_id)
  have hv : Measurable v :=
    (hf.comp (spinPair_cont.measurable.comp
      ((measurable_const.prodMk (hm.comp measurable_fst)).prodMk measurable_snd.neg)).fst).mul
      (hn.comp measurable_fst)
  let f := Prod.map g (id : ℝ → ℝ)
  have he : MeasurePreserving f (ν.prod Turn.arc) ((ν₀).prod Turn.arc) :=
    h.prod (show MeasurePreserving id Turn.arc Turn.arc from ⟨measurable_id,Measure.map_id⟩)
  have hg := integral_map he.measurable.aemeasurable
    (show AEStronglyMeasurable v ((ν.prod Turn.arc).map f) from hv.aestronglyMeasurable)
  rw [he.map_eq] at hg
  exact hg

theorem primitive_functional [StandardBorelSpace Ω] [Nonempty Ω]
    (he : Align j k (shiftBundle l x))
    {F G : Raw.Tape a → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable (fun z => F (Raw.localField W a j z)^2) ν₀)
    (hh : Integrable (fun z => G (Raw.localField W a k z)^2) ν₀)
    (hs : ∀ᵐ z ∂π.law, F (Raw.localField W a j z.1) = G (Raw.localField W a k z.2))
    (L : Directions l →L[ℝ] ℝ) :
    ∀ᵐ z ∂π.law, L (shiftBundle l x (Raw.primitive W a j F z.1)) =
      L (Raw.primitive W a k G z.2) := by
  letI : IsProbabilityMeasure π.law := π.probability
  let X := Raw.localField W a j
  let Y := Raw.localField W a k
  let J := shiftBundle l x
  let K := L.comp J.toContinuousLinearEquiv.toContinuousLinearMap
  have hk : J (K.adjoint 1) = L.adjoint 1 := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨v,rfl⟩ := J.surjective w
    rw [J.inner_map_map,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hx : Measurable X := (Raw.local_test W a j).measured
  have hy : Measurable Y := (Raw.local_test W a k).measured
  have ht := rotate_paired ((hx.comp measurable_fst).prodMk (hy.comp measurable_snd))
    (π.paired_rotation a he) hf hg hs
  have hp := Raw.integralSample_ae W (j:=j) (X:=X)
    (Filter.EventuallyEq.rfl) hf hi K
  have hq := Raw.integralSample_ae W (j:=k) (X:=Y)
    (Filter.EventuallyEq.rfl) hg hh L
  have hu := π.shifted_sample (project j (K.adjoint 1))
  rw [he,hk] at hu
  filter_upwards [ht,π.left.quasiMeasurePreserving.ae hp,π.right.quasiMeasurePreserving.ae hq]
    with z h₁ h₂ h₃
  refine h₂.symm.trans (Eq.trans ?_ h₃)
  rw [pushed_integral π.left X hx F hf,pushed_integral π.right Y hy G hg]
  apply integral_congr_ae
  filter_upwards [h₁,Measure.quasiMeasurePreserving_fst.ae hu] with p ha hb
  exact congrArg₂ (·*·) ha hb

theorem primitive_shift [StandardBorelSpace Ω] [Nonempty Ω]
    (he : Align j k (shiftBundle l x))
    {F G : Raw.Tape a → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable (fun z => F (Raw.localField W a j z)^2) ν₀)
    (hh : Integrable (fun z => G (Raw.localField W a k z)^2) ν₀)
    (hs : ∀ᵐ z ∂π.law, F (Raw.localField W a j z.1) = G (Raw.localField W a k z.2)) :
    ∀ᵐ z ∂π.law, shiftBundle l x (Raw.primitive W a j F z.1) =
      Raw.primitive W a k G z.2 := by
  letI : MeasurableSpace (Directions l) := borel _
  letI : BorelSpace (Directions l) := ⟨rfl⟩
  obtain ⟨L,hL⟩ := Raw.atlas_separating (Directions l)
  filter_upwards [ae_all_iff.mpr fun i => π.primitive_functional he hf hg hi hh hs (L i)]
    with z hz
  exact hL.injective (funext hz)

end Coupling

end Critical.Tangent.FreeSum
