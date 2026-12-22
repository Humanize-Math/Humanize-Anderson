import Critical.AnnulusFreeTransport

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory PAM4D FixedMass TopologicalSpace
open scoped FixedMass ContinuousMap
local instance whirlMapShiftCoordinateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

set_option maxHeartbeats 480000



def shiftArgument (z : UnitTorus) : C(UnitTorus,UnitTorus) :=
  ⟨(· - z),continuous_id.sub continuous_const⟩

theorem shift_preserves (z : UnitTorus) :
    MeasurePreserving (shiftArgument z) (volume : Measure UnitTorus) volume := by
  simpa only [shiftArgument,ContinuousMap.coe_mk,sub_eq_add_neg,MeasurableEquiv.coe_addRight]
    using measurePreserving_add_right (volume : Measure UnitTorus) (-z)

def shiftNoise (z : UnitTorus) : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftArgument z) (shift_preserves z)

theorem shift_sample (z : UnitTorus) (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    shiftNoise z (φ.test hε (x-z)) = φ.test hε x := by
  refine isometric_samples φ hε (shiftArgument z) (shift_preserves z) ?_ x
  intro u v
  simp only [shiftArgument,ContinuousMap.coe_mk,sub_sub_sub_cancel_right]

namespace Coupling
variable {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {z : UnitTorus} (π : Coupling W (shiftNoise z))

theorem sample (i : ℕ) (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p ∂π.law, φ.sample W ε (p.2 i) = (φ.sample W ε (p.1 i)).comp (shiftArgument z) := by
  let T := denseSeq UnitTorus
  have hh (n : ℕ) :
      ∀ᵐ p ∂π.law, φ.sample W ε (p.2 i) (T n) = φ.sample W ε (p.1 i) (T n-z) := by
    have hu := π.test i (φ.test hε (T n-z))
    rw [shift_sample] at hu
    filter_upwards [hu,((Seed.projection P i).comp π.left).quasiMeasurePreserving.ae
      (φ.sample_ae W hε (T n-z)),((Seed.projection P i).comp π.right).quasiMeasurePreserving.ae
      (φ.sample_ae W hε (T n))] with p hp h₁ h₂
    exact h₂.trans ((congrArg Complex.ofReal hp).trans h₁.symm)
  filter_upwards [ae_all_iff.mpr hh] with p hp
  apply ContinuousMap.coe_injective
  apply (denseRange_denseSeq UnitTorus).equalizer (ContinuousMap.continuous _)
    (ContinuousMap.continuous _)
  exact funext hp

end Coupling

end Critical.Tangent.FreeSum
