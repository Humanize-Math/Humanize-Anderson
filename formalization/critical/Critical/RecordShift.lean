import Critical.RecordOriginal
import Critical.CoarseShift

/-!
# Gaussian translation between two records at a common matrix

Anchor the scalar kernel at the first record. The reference mass is
removed in the argument of the measurable inverse. Replacing it by
the second mass produces exactly the second physical operator on
the common Fourier domain. The corresponding inverse versions agree
almost surely by uniqueness of the two-sided inverse.
-/
noncomputable section
namespace Critical.Record.Point
open PAM4D FixedMass Readout MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {N L : ℝ} (p q : Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def massVersion (x : Ω × ℝ) : Fourier :=
  kernel16 ((p.sample φ W).resolver.inverse (-1) (x.1,x.2 - p.c))

theorem massVersion_measurable : Measurable (p.massVersion φ W) :=
  kernel16_continuous.measurable.comp
    (((p.sample φ W).resolver.inverse_measurable (-1)).comp
      (measurable_fst.prodMk (measurable_snd.sub_const p.c)))

private theorem common_kinetic (hG : p.G = q.G) : p.kinetic = q.kinetic := by
  have he {G H : KineticMatrix} (u : matrixCube G (1/8)) (v : matrixCube H (1/8))
      (h : G = H) : matrixKinetic G u = matrixKinetic H v := by
    subst H
    rfl
  exact he _ _ hG

theorem mass_operator (hi : p.i = q.i) (hG : p.G = q.G) (x : Ω × ℝ) :
    shifted (p.sample φ W).A (-1) (x.1,q.c - p.g*x.2 - p.c) =
      shifted (q.sample φ W).A q.g x := by
  have hn : p.noise φ W x = q.noise φ W x := by
    unfold noise g
    rw [hi]
  ext u : 1
  have hu := p.physical φ W x u
  rw [shifted_apply] at hu
  rw [shifted_apply,q.physical,← p.common_kinetic q hG,← hn]
  change (p.sample φ W).A x.1 u - (((-1)*(q.c-p.g*x.2-p.c):ℝ):ℂ) • (u : UnitTorusL2) = _
  rw [sub_eq_iff_eq_add.mp hu,neg_one_mul]
  simp only [Complex.ofReal_neg,Complex.ofReal_sub,sub_smul,neg_smul]
  abel

theorem massLaw_eq (hi : p.i = q.i) (hG : p.G = q.G) :
    q.law φ W = CoarseShift.massLaw P (p.massVersion_measurable φ W) p.g q.c := by
  apply Subtype.ext
  change (normalProduct P : Measure (Ω × ℝ)).map (q.X φ W) =
    (normalProduct P : Measure (Ω × ℝ)).map
      (CoarseShift.massKernel (p.massVersion φ W) p.g q.c)
  apply Measure.map_congr
  filter_upwards [q.ae_inverse φ W] with x hx
  rw [← p.mass_operator q φ W hi hG x] at hx
  exact congrArg kernel16 (hx.unique ((p.sample φ W).resolver.inverse_of_exists hx))

theorem shared_massLaw (hi : p.i = q.i) (hG : p.G = q.G) :
    p.law φ W = CoarseShift.massLaw P (p.massVersion_measurable φ W) p.g p.c ∧
    q.law φ W = CoarseShift.massLaw P (p.massVersion_measurable φ W) p.g q.c :=
  ⟨p.massLaw_eq p φ W rfl rfl,p.massLaw_eq q φ W hi hG⟩

theorem g_positive : 0 < p.g :=
  div_pos p.i.coupling_pos (Real.sqrt_pos.mpr p.i.length_pos)

theorem coupling_scale : 1 ≤ Real.sqrt N * p.g := by
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hy : p.i.y = 2*Real.pi^2 * (p.g⁻¹)^2 := p.i.reciprocal
  have hs : (p.g⁻¹)^2 ≤ N := by
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (p.g⁻¹)),hy,p.size.upper]
  have hN : 0 ≤ N := (sq_nonneg _).trans hs
  have hu : p.g⁻¹ ≤ Real.sqrt N := le_of_sq_le_sq
    (hs.trans_eq (Real.sq_sqrt hN).symm) (Real.sqrt_nonneg _)
  exact (inv_mul_cancel₀ p.g_positive.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right hu p.g_positive.le)

theorem translation {U V : Law} {C α e v r s : ℝ}
    (hi : p.i = q.i) (hG : p.G = q.G) (hC : 12*GaussianShift.peak ≤ C)
    (h₁ : RealAxis.BLBound (U : Measure Fourier) (p.law φ W : Measure Fourier) r)
    (h₂ : RealAxis.BLBound (V : Measure Fourier) (q.law φ W : Measure Fourier) s)
    (hr : Lifts.Reading α e (N^(1/4:ℝ)*(q.c-p.c)) v)
    (he : 3*(Real.sqrt r + Real.sqrt s) ≤ e) :
    Lifts.Translation N C α e v (dist (ScaledLP.homeo.symm U) (ScaledLP.homeo.symm V)) := by
  obtain ⟨hp,hq⟩ := p.shared_massLaw q φ W hi hG
  rw [hp] at h₁
  rw [hq] at h₂
  have hc : 0 ≤ C := le_trans (by have := GaussianShift.peak_pos; positivity) hC
  refine CoarseShift.translation P (p.massVersion_measurable φ W) (δ := q.c-p.c)
    p.g_positive h₁ ?_ ?_ hr he
  · rw [add_sub_cancel]
    exact h₂
  · rw [← Real.sqrt_eq_rpow,mul_assoc]
    exact hC.trans (le_mul_of_one_le_right hc p.coupling_scale)

end Critical.Record.Point

