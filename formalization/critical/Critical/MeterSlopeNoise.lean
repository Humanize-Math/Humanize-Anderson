import Critical.MeterSlopeTest
import Critical.MeterVersion

/-! A continuous random divided difference, coupled to the given
mollified field at every fixed pair of scales. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

abbrev Surface (a : ℝ) := C(Range a × Range a,C(UnitTorus,ℂ))

private def assemble (Z : Range a × Domain a → ℝ) (hz : Continuous Z) : Surface a :=
  ⟨fun p => ⟨fun x => (Z (p.1,p.2,x):ℂ),
      Complex.continuous_ofReal.comp (hz.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))⟩,
    by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (Complex.continuous_ofReal.comp (hz.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩

private theorem scale_ae (f : RealTorusL2) (c : ℝ) :
    (fun ω => c * W.evaluate f ω) =ᵐ[P] W.evaluate (c • f) := by
  simpa only [Finset.sum_singleton] using W.ae_evaluate_finset_smul ({()} : Finset Unit)
    (fun _ => c) (fun _ => f)

def Coupled (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (Z : Ω → Surface a) : Prop :=
  ∀ u v : Range a, ∀ᵐ ω ∂P,
    ((u:ℝ)-v) • Z ω (u,v) = φ.sample W u ω - φ.sample W v ω

include ha in
theorem slope_noise (hu : a ≤ 1) : ∃ Z : Ω → Surface a, Coupled φ W Z := by
  classical
  obtain ⟨K,hK,hl⟩ := testRate_lip φ ha
  obtain ⟨X,_,hv,hz⟩ := interpolate W hK (show (0:ℝ) < 2 by norm_num) hl
    (J := Index) (grid hu) (cover₂ ha hu) size
  let Z (ω : Ω) : Surface a :=
    if h : Continuous (fun t => X (t,ω)) then assemble (fun t => X (t,ω)) h else 0
  refine ⟨Z,fun u v => ?_⟩
  have heq (x : UnitTorus) : ∀ᵐ ω ∂P,
      (((u:ℝ)-v) • Z ω (u,v)) x = (φ.sample W u ω - φ.sample W v ω) x := by
    have hg := scale_ae W (testRate φ ha (u,v,x)) ((u:ℝ)-v)
    rw [testRate_eq] at hg
    filter_upwards [hz,hv (u,v,x),hg,W.ae_evaluate_sub (test φ ha (u,x)) (test φ ha (v,x)),
      φ.sample_ae W (ha.trans_le u.property.1) x,
      φ.sample_ae W (ha.trans_le v.property.1) x] with ω hw hx h₁ h₂ h₃ h₄
    rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,h₃,h₄,Complex.real_smul,
      ← Complex.ofReal_sub]
    have hZ : Z ω (u,v) x = (X ((u,v,x),ω) : ℂ) := by
      unfold Z
      rw [dif_pos hw]
      rfl
    rw [hZ,hx,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (h₁.trans h₂.symm)
  filter_upwards [ae_all_iff.mpr (fun n => heq (TopologicalSpace.denseSeq UnitTorus n))]
    with ω hw
  exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
    (((u:ℝ)-v) • Z ω (u,v)).continuous (φ.sample W u ω - φ.sample W v ω).continuous
    (funext hw))

end Critical.Shield.RollingNoise.Six
