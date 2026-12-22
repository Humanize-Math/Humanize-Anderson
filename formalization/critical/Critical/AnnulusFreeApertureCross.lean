import Critical.AnnulusFreeApertureAverage
import Critical.AnnulusFreeApertureFee
import Critical.AnnulusFreeApertureShift

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology Metric PAM4D FixedMass
open Cylindrical Cylindrical.Channel Cylindrical.Local
open scoped FixedMass InnerProductSpace Classical
local instance whirlApertureCrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : ℕ} {r : Regions UnitTorus μ} {H : Set Ω}
    {x : UnitTorus} {R c M B : ℝ} {Y : Ω → Directions l}
    {F : Ω → (Directions l) →L[ℝ] ℝ}

def crossBeams (l : ℕ) (x y : UnitTorus) (R S : ℝ) :
    Directions l →L[ℝ] Directions l :=
  (beams l x R).comp (beams l y S)

theorem aperture_cross {y : UnitTorus} {S : ℝ}
    (hu : r.info (closedBall x R) ≤ m₀)
    (hi : Integrable F μ) (hc : 0 ≤ c) (hH : MeasurableSet H)
    (hy : Even.Bound μ 128 Y B)
    (hs : ∀ᵐ z ∂μ, ∀ i, Supported (Y z i) (closedBall y S))
    (hf : Even.Bound μ 2 (fun z => (F z).comp (crossBeams l x y R S)) M) :
    Integrable (fun z => apertureField μ r H x R c F z (Y z)) μ ∧
    |∫ z, apertureField μ r H x R c F z (Y z) ∂μ| ≤ M*B := by
  let V := (fun z => apertureField μ r H x R c F z (Y z))
  have hv : Integrable V μ := by
    have hh : Continuous (fun q : ((Directions l) →L[ℝ] ℝ) × (Directions l) => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    refine Integrable.mono' ((hy.mem.integrable (by norm_num)).norm.const_mul c)
      (hh.comp_aestronglyMeasurable ((aperture_local (F:=F) (c:=c)
        hH hu).aestronglyMeasurable.prodMk hy.measured)) (.of_forall fun z => ?_)
    exact (apertureField μ r H x R c F z).le_of_opNorm_le (aperture_bound hc z) _
  let L : (Directions l →L[ℝ] ℝ) →L[ℝ] (Directions l →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Directions l) (Directions l) ℝ).flip
      (crossBeams l x y R S)
  let T := μ[L ∘ F|r.info (closedBall x R)]
  have ht : Even.Bound μ 2 T M := aperture_average hu hf
  have ha : Integrable (fun z => ‖T z‖ * ‖Y z‖) μ := by
    have h₁ : MemLp (fun z => ‖T z‖) 2 μ := by simpa using ht.norm.mem
    have h₂ : MemLp (fun z => ‖Y z‖) 2 μ := by simpa using (hy.limit (by decide : 2 ≤ 128)).norm.mem
    exact h₁.integrable_mul h₂
  refine ⟨hv,?_⟩
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm V).trans ((integral_mono_ae hv.norm ha ?_).trans
    (aperture_product ht (hy.limit (by decide))))
  filter_upwards [after_conditional hu L hi,hs] with z hz hs'
  have he : T z = L (μ[F|r.info (closedBall x R)] z) := hz.symm
  simp only [V,apertureField]
  split
  · have hh := (T z).le_opNorm (Y z)
    exact le_trans (le_of_eq (by
      congr 1
      rw [he]
      change _ = μ[F|r.info (closedBall x R)] z (beams l x R (beams l y S (Y z)))
      rw [beams_fix hs']
      rfl)) hh
  rw [ContinuousLinearMap.zero_apply,norm_zero]
  positivity

end Critical.Tangent.FreeSum
