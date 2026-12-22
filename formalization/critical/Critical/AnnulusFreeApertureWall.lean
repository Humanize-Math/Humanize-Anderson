import Critical.AnnulusFreeApertureCross

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology Metric PAM4D FixedMass
open Cylindrical Cylindrical.Channel Cylindrical.Local
open scoped FixedMass InnerProductSpace Classical
local instance whirlApertureWallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : ℕ} {r : Regions UnitTorus μ} {H : Set Ω}
    {x : UnitTorus} {R c M B : ℝ} {Y : Ω → Directions l}
    {F : Ω → (Directions l) →L[ℝ] ℝ}


omit [StandardBorelSpace Ω] in
theorem supported_cost (hy : Even.Bound μ 128 Y B)
    (hs : ∀ᵐ z ∂μ, ∀ i, Supported (Y z i) (closedBall x R))
    (hf : Even.Bound μ 2 (fun z => (F z).comp (beams l x R)) M) :
    Integrable (fun z => F z (Y z)) μ ∧ |∫ z, F z (Y z) ∂μ| ≤ M*B := by
  let G := fun z => (F z).comp (beams l x R)
  have he : (fun z => G z (Y z)) =ᵐ[μ] (fun z => F z (Y z)) := by
    filter_upwards [hs] with z hz
    simp only [G,ContinuousLinearMap.comp_apply,beams_fix hz]
  have hi : Integrable (fun z => ‖G z‖ * ‖Y z‖) μ := by
    have h₁ : MemLp (fun z => ‖G z‖) 2 μ := by simpa using hf.norm.mem
    have h₂ : MemLp (fun z => ‖Y z‖) 2 μ := by simpa using (hy.limit (by decide : 2 ≤ 128)).norm.mem
    exact h₁.integrable_mul h₂
  have hh : Continuous (fun q : ((Directions l) →L[ℝ] ℝ) × (Directions l) => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hp : ∀ᵐ z ∂μ, ‖G z (Y z)‖ ≤ ‖G z‖ * ‖Y z‖ :=
    .of_forall fun z => (G z).le_opNorm _
  have hk : Integrable (fun z => G z (Y z)) μ :=
    Integrable.mono' hi (hh.comp_aestronglyMeasurable (hf.measured.prodMk hy.measured)) hp
  refine ⟨hk.congr he,?_⟩
  rw [←integral_congr_ae he,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hk.norm hi hp).trans
    (aperture_product hf (hy.limit (by decide))))

theorem aperture_near_cost {G : Ω → (Directions l) →L[ℝ] ℝ} {a : UnitTorus} {S δ : ℝ}
    (hu : r.info (closedBall x R) ≤ m₀)
    (hi : Integrable F μ) (hM : ∀ᵐ z ∂μ, ‖F z‖ ≤ M) (hM' : 0 ≤ M)
    (hc : 0 < c) (hH : ∀ᵐ z ∂μ, z ∈ H) (hH' : MeasurableSet H)
    (hy : Even.Bound μ 128 Y B)
    (hm : StronglyMeasurable[r.completed.info (closedBall x R)] Y)
    (hsub : closedBall a S ⊆ closedBall x R)
    (hs : ∀ᵐ z ∂μ, ∀ i, Supported (Y z i) (closedBall a S))
    {E : Set Ω} (hE : MeasurableSet E)
    (hg : ∀ᵐ z ∂μ, z ∉ E → ‖F z‖ ≤ c/2)
    (hδ : Even.Bound μ 2 (fun z => (F z - G z).comp (beams l a S)) δ) :
    let V := fun z => apertureField μ r H x R c F z (Y z) - G z (Y z)
    Integrable V μ ∧ |∫ z, V z ∂μ| ≤ δ*B + Real.sqrt (μ.real E*M/(c/2))*(M*B) := by
  intro V
  have hs' : ∀ᵐ z ∂μ, ∀ i, Supported (Y z i) (closedBall x R) := by
    filter_upwards [hs] with z hz
    intro i
    filter_upwards [hz i] with y ht
    exact fun hh => ht (fun h => hh (hsub h))
  have h₁ := aperture_fee hu hi hM hM' hc hH hm hy hs' hE hg
  have h₂ := supported_cost (F:=fun z => F z - G z) hy hs hδ
  simp only [ContinuousLinearMap.sub_apply] at h₂
  have hh : Continuous (fun q : ((Directions l) →L[ℝ] ℝ) × (Directions l) => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  let U z := apertureField μ r H x R c F z (Y z) - F z (Y z)
  have h₃ : Integrable U μ := by
    have hy' := (hy.mem.integrable (by norm_num)).norm
    refine (Integrable.mono' (hy'.const_mul c)
      (hh.comp_aestronglyMeasurable ((aperture_local (F:=F) (c:=c)
        hH' hu).aestronglyMeasurable.prodMk hy.measured)) (.of_forall fun z => ?_)).sub
        (Integrable.mono' (hy'.const_mul M) (hh.comp_aestronglyMeasurable (hi.1.prodMk hy.measured)) ?_)
    · exact (apertureField μ r H x R c F z).le_of_opNorm_le (aperture_bound hc.le z) _
    filter_upwards [hM] with z hz
    exact (F z).le_of_opNorm_le hz _
  have he : V = (fun z => F z (Y z) - G z (Y z)) + U := by
    funext z
    simp only [V,U,Pi.add_apply]
    ring
  rw [he]
  refine ⟨h₂.1.add h₃,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₂.1 h₃]
  exact (abs_add_le _ _).trans (add_le_add h₂.2 h₁)

end Critical.Tangent.FreeSum
