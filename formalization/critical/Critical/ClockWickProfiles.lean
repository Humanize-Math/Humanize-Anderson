import Critical.ClockWickFlow

/-! The two binary patterns, the projected mean term and the joined tree coefficient at the source time. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 550000

variable {G D : KineticMatrix} {k : Grid 4} {t a b c e : ℝ}

theorem jRaw_leg (G : KineticMatrix) (k : Grid 4) (a t : ℝ) :
    jRaw G k a t = eRaw G k a t * halfJ (arg G t k) := by
  let f (s q : ℝ) := (q-1)*arg G t k*Real.exp (-(q*s)*arg G t k)
  have he : halfJ (arg G t k) = ∫ s in (0:ℝ)..(1/2), ∫ q in (0:ℝ)..1, f s q := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs => ?_)
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hs
    exact (kernelSlope_eq _ hs.1).symm
  have hd : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0:ℝ) (1/2))).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hd.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he' : (∫ s in (0:ℝ)..(1/2), ∫ q in (0:ℝ)..1, f s q) =
      ∫ q in (0:ℝ)..1, ∫ s in (0:ℝ)..(1/2), f s q := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    exact integral_integral_swap (f:=f) hi
  rw [jRaw,he,he',← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  unfold xRaw eRaw f
  rw [show -((a+s*q-1)*arg G t k) = -((a-1)*arg G t k) + -(q*s)*arg G t k by ring,
    Real.exp_add]
  ring

theorem kRaw_leg (G : KineticMatrix) (k : Grid 4) (a t : ℝ) :
    kRaw G k a t = eRaw G k a t * cutoff (arg G t k) := by
  rw [kRaw,cutoff,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  unfold eRaw
  rw [← Real.exp_add]
  congr 1
  ring

def pairCorrection (G D : KineticMatrix) (t b n : ℝ) (k : Grid 4) :=
  b*κ*(2*(1-cutoff (arg G t k))+n*halfJ (arg G t k)) -
    2*arg D t k*cutoff (arg G t k)

def binaryTarget (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  let X := pairCorrection G D t b 3 k
  let Y := pairCorrection G D t b 2 k
  let P := Real.exp (-arg G t k)
  2*(2+4*P + 2*X + P*(6*X+2*Y))

def linearTarget (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  let P := Real.exp (-arg G t k)
  (-(24*b*κ+4*P*(b*κ+arg D t k)))*(4*cutoff (arg G t k)+2)

def boxTarget (G : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  2*b*κ*treesRaw G k t

theorem raw_splitting (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :
    2*raw G D b k t =
      binaryTarget G D t b k + boxTarget G t b k + linearTarget G D t b k := by
  have he : eRaw G k 2 t = Real.exp (-arg G t k) := by norm_num [eRaw]
  have hi : eRaw G k 1 t = 1 := by simp [eRaw]
  simp only [raw,baseRaw,mainRaw,pairRaw,kineticRaw,binaryTarget,boxTarget,linearTarget,
    pairCorrection,kRaw_leg,jRaw_leg,he,hi,show arg D t k = t*axisValue D k from rfl]
  ring

end Critical.TwoLoop.Quadrature
