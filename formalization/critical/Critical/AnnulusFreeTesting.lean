import Critical.AnnulusFreeAssembly

/-! The continuous two-endpoint profile really tests the old kernel.
The formula is a Bochner integral over both physical points. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : 2*t ≤ r^2) (hu : r^2 ≤ 1) (a : HeatSymbol)

theorem heat_test {s : ℝ} (hs : 0 < s) (T : UnitTorusOperator)
    (u v : UnitTorusL2) (f g : UnitTorus → ℂ) (hf : Continuous f) (hg : Continuous g)
    (heu : f =ᵐ[(volume : Measure UnitTorus)] u) (hv : g =ᵐ[(volume : Measure UnitTorus)] v) :
    (∫ z, conj (f z.1) * (physicalHeatSmoothedKernel hs T z * g z.2)
      ∂(volume : Measure UnitTorus).prod volume) =
      ⟪torusFourierHeat s hs.le u,T (torusFourierHeat s hs.le v)⟫_ℂ := by
  let K := physicalHeatSmoothedKernel hs T
  have hm : Continuous (fun z : UnitTorus × UnitTorus => conj (f z.1) * (K z * g z.2)) :=
    (Complex.continuous_conj.comp (hf.comp continuous_fst)).mul
      ((continuous_physicalHeatSmoothedKernel hs T).mul (hg.comp continuous_snd))
  have hi := hm.integrable_of_hasCompactSupport
    (μ:=(volume : Measure UnitTorus).prod volume) (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi,torusFourierHeat_inner_symmetric hs.le,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heu,physicalHeatSmoothedKernel_is_integral_kernel hs T v] with x hx hK
  rw [integral_const_mul, hx,RCLike.inner_apply,mul_comm,← hK]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  rw [hy]

def outgoing
    (x : UnitTorus) := ((r^4:ℝ):ℂ) • rescale ht h hu a
      (physicalHeatVector (show 0 < r^2/16-t/16 by linarith only [h,ht]) x)

def test
    (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :=
  (∫ z, conj (profile hr ht h hu a x.1 z.1) *
    (physicalHeatSmoothedKernel (show 0 < t/16 by linarith only [ht]) T z *
      profile hr ht h hu a x.2 z.2) ∂(volume : Measure UnitTorus).prod volume)

theorem test_eq (T : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    test hr ht h hu a T x =
      let H := torusFourierHeat (L:=1) (t/16) (by linarith only [ht])
      ⟪H (outgoing ht h hu a x.1), T (H (outgoing ht h hu a x.2))⟫_ℂ :=
  heat_test (show 0 < t/16 by linarith) T _ _ _ _ (profile_cont hr ht h hu a x.1)
    (profile_cont hr ht h hu a x.2) (profile_ae hr ht h hu a x.1) (profile_ae hr ht h hu a x.2)

end Critical.Tangent.FreeSum.Weight
