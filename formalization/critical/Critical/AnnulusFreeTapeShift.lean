import Critical.AnnulusFreeCoordinateShift
import Critical.AnnulusFreeAtlas

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace Set Filter
open scoped ScoreNoise FixedMass ContinuousMap
local instance whirlTapeShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlTapeShiftMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance whirlTapeShiftBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000
open Cylindrical Cylindrical.Channel

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {l : ℕ} {a : Fin l → Channel}
  {j k : RealTorusL2 →ₗᵢ[ℝ] Directions l}
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

def Align (j k : RealTorusL2 →ₗᵢ[ℝ] Directions l) (e : Directions l ≃ₗᵢ[ℝ] Directions l) :=
  ∀ u, e (project j u) = project k (e u)

theorem Align.swap {e : Directions l ≃ₗᵢ[ℝ] Directions l} (he : Align j k e) :
    Align k j e.symm := by
  intro u
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]

theorem local_probe_read (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Fin l → Channel) (j : RealTorusL2 →ₗᵢ[ℝ] Directions l)
    (L : Raw.Tape a →L[ℝ] ℝ) :
    ∀ᵐ z ∂μ, (joint W l).read (project j (probe (Raw.fullShift a) L)) z =
      L (Raw.localField W a j z) := by
  have hh := (Raw.local_test W a j).linear L
  rw [Projection.local_probe,projection_probe] at hh
  exact hh

def tapeInfo (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Fin l → Channel) (j : RealTorusL2 →ₗᵢ[ℝ] Directions l) :=
  MeasurableSpace.comap (Raw.localField W a j) inferInstance

private theorem tape_pull {e : Directions l ≃ₗᵢ[ℝ] Directions l} {Y : Type}
    [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℕ → Ω}
    (a : Fin l → Channel) (hf : MeasurePreserving f ν (μ)) (hg : MeasurePreserving g ν (μ))
    (he : Align j k e)
    (hu : ∀ u, ∀ᵐ z ∂ν, (joint W l).read u (f z) = (joint W l).read (e u) (g z)) :
    (tapeInfo W a j).comap f ≤ represented ν g (tapeInfo W a k) := by
  obtain ⟨L,hL⟩ := Raw.atlas_separating (Raw.Tape a)
  have ht (i : ℕ) : Measurable[represented ν g (tapeInfo W a k)]
      (fun z => L i (Raw.localField W a j (f z))) := by
    intro B hB
    let u := probe (Raw.fullShift a) (L i)
    refine ⟨_,⟨_,Raw.read_measurable a (e u) hB,rfl⟩,?_⟩
    filter_upwards [hf.quasiMeasurePreserving.ae (local_probe_read W a j (L i)),
      hg.quasiMeasurePreserving.ae (Raw.read_local W a k (e u)),hu (project j u)]
      with z h₁ h₂ h₃
    rw [he] at h₃
    exact congrArg B (h₁.symm.trans (h₃.trans h₂.symm))
  have hc : Measurable[represented ν g (tapeInfo W a k)]
      (fun z i => L i (Raw.localField W a j (f z))) := by
    letI : MeasurableSpace Y := represented ν g (tapeInfo W a k)
    exact measurable_pi_lambda _ ht
  have hs : Measurable[represented ν g (tapeInfo W a k)]
      (fun z => Raw.localField W a j (f z)) := hL.measurable_comp_iff.mp hc
  rintro A ⟨_,⟨B,hB,rfl⟩,rfl⟩
  exact hs hB

namespace Coupling
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))

theorem shifted_read (u : Directions l) :
    ∀ᵐ z ∂π.law, (joint W l).read u z.1 = (joint W l).read (shiftBundle l x u) z.2 := by
  filter_upwards [ae_all_iff.mpr fun i : Fin l => π.test i.val (u i)] with z hz
  change (∑ i : Fin l, W.evaluate (u i) (z.1 i)) = ∑ i : Fin l, W.evaluate (shiftNoise x (u i)) (z.2 i)
  exact Finset.sum_congr rfl fun i _ => (hz i).symm

theorem shifted_sample (u : Directions l) :
    ∀ᵐ z ∂π.law, scalarSample W u z.1 = scalarSample W (shiftBundle l x u) z.2 := by
  filter_upwards [π.shifted_read u, π.left.quasiMeasurePreserving.ae (scalarSample_ae W u),
    π.right.quasiMeasurePreserving.ae (scalarSample_ae W (shiftBundle l x u))] with z h₁ h₂ h₃
  exact h₂.trans (h₁.trans h₃.symm)

theorem tape_cond (a : Fin l → Channel) (he : Align j k (shiftBundle l x))
    {F G : (ℕ → Ω) → ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hfg : (F ∘ Prod.fst) =ᵐ[π.law] G ∘ Prod.snd) :
    ((μ)[F|tapeInfo W a j] ∘ Prod.fst) =ᵐ[π.law] (μ)[G|tapeInfo W a k] ∘ Prod.snd := by
  haveI : IsFiniteMeasure π.law := ⟨by
    have hp : π.law Set.univ = (μ) Set.univ := by
      rw [← π.left.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
    exact hp.trans_lt (measure_lt_top _ _)⟩
  refine matched_cond (Raw.local_test W a j).measured.comap_le
    (Raw.local_test W a k).measured.comap_le π.left π.right
    (tape_pull a π.left π.right he π.shifted_read) ?_ hF hG hfg
  apply tape_pull a π.right π.left he.swap
  intro u
  filter_upwards [π.shifted_read ((shiftBundle l x).symm u)] with z hz
  rw [LinearIsometryEquiv.apply_symm_apply] at hz
  exact hz.symm

end Coupling

end Critical.Tangent.FreeSum
