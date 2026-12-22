import Critical.AnnulusFreeCoordinates
import Critical.AnnulusFreeInformation
import Critical.AnnulusBallRaw

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace
open scoped FixedMass ContinuousMap
local instance whirlMapSigmaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

set_option maxHeartbeats 480000




open Shield.Alarm.OffBall

theorem shift_noise_cancel (v : UnitTorus) (u : RealTorusL2) :
    shiftNoise v (shiftNoise (-v) u) = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (shiftNoise (-v) u) (shift_preserves v),
    (shift_preserves v).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving u (shift_preserves (-v)))] with x hx hy
  exact hx.trans (hy.trans (congrArg (fun p => u p)
    (show (x-v)-(-v) = x by abel)))

private theorem raw_pull {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℕ → Ω} {U V : Set UnitTorus} {v : UnitTorus}
    (huv : ∀ x, x-v ∈ U → x ∈ V)
    (ht : ∀ i u, ∀ᵐ p ∂ν, W.evaluate (shiftNoise v u) (g p i) = W.evaluate u (f p i)) :
    (rawInfo W U).space.comap f ≤ represented ν g (rawInfo W V).space := by
  have hh (i : ℕ × RawTest U) :
      Measurable[represented ν g (rawInfo W V).space] (fun p => rawRead W U (f p) i) := by
    have hs : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ V → shiftNoise v i.2.val x = 0 := by
      filter_upwards [Lp.coeFn_compMeasurePreserving i.2.val (shift_preserves v),
        (shift_preserves v).quasiMeasurePreserving.ae i.2.property] with x hx hy
      exact fun hv => hx.trans (hy (fun h => hv (huv x h)))
    intro A hA
    refine ⟨_,raw_test_measurable W i.1 hs hA,?_⟩
    filter_upwards [ht i.1 i.2.val] with p hp
    exact congrArg A hp.symm
  have hm : Measurable[represented ν g (rawInfo W V).space]
      (fun p => rawRead W U (f p)) := by
    letI : MeasurableSpace X := represented ν g (rawInfo W V).space
    exact measurable_pi_lambda _ hh
  rintro A ⟨_,⟨B,hB,rfl⟩,rfl⟩
  exact hm hB

namespace Coupling
variable {v : UnitTorus} (π : Coupling W (shiftNoise v))

theorem shifted_cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V : Set UnitTorus} (huv : ∀ x, x-v ∈ U ↔ x ∈ V)
    {F G : (ℕ → Ω) → E} (hF : Integrable F μ) (hG : Integrable G μ)
    (hfg : (F ∘ Prod.fst) =ᵐ[π.law] G ∘ Prod.snd) :
    ((μ)[F|(rawInfo W U).space] ∘ Prod.fst) =ᵐ[π.law] (μ)[G|(rawInfo W V).space] ∘ Prod.snd := by
  haveI : IsFiniteMeasure π.law := ⟨by
    have hp : π.law Set.univ = (μ) Set.univ := by
      rw [← π.left.map_eq,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
    exact hp.trans_lt (measure_lt_top _ _)⟩
  refine matched_cond (rawRead_measurable W U).comap_le (rawRead_measurable W V).comap_le
    π.left π.right (raw_pull (fun x => (huv x).mp) π.test) ?_ hF hG hfg
  apply raw_pull (v := -v)
  · intro x hx
    simpa only [sub_neg_eq_add,add_sub_cancel_right] using (huv (x-(-v))).mpr hx
  intro i u
  filter_upwards [π.test i (shiftNoise (-v) u)] with p hp
  rw [shift_noise_cancel] at hp
  exact hp.symm

end Coupling

end Critical.Tangent.FreeSum
