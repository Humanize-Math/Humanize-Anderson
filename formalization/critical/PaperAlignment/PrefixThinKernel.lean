import PaperAlignment.PrefixSpareClock
import PaperAlignment.PrefixFractionBound

/-! Insert the remaining fraction in both legs and keep the original kinetic operator. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall OffBall.Source Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance shortJoinedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance shortJoinedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

def thinLink (a : RealAxis.HeatSymbol) (x : ℝ) := OffBall.Source.triple (OffBall.Gaussian.link a x) (spareFog x)

theorem thinLink_pair (a : RealAxis.HeatSymbol) (x : ℝ) (V : UnitTorusOperator)
    (hs : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ)
    (hr : ∀ f, unitTorusL2Conjugation (V f) = V (unitTorusL2Conjugation f)) :
    OffBall.Source.raw (short_time x) (V * connector a x * V) = OffBall.Source.triple (thinLink a x) (OffBall.Source.raw (short_time x) V) := by
  ext ⟨u,v⟩
  let F (z : OffBall.Source.space) := ⟪V (shortWave x u),H x z.1⟫_ℂ * kernel a x z *
      ⟪H x z.2,V (shortWave x v)⟫_ℂ
  have hc : Continuous F :=
    ((continuous_const.inner ((h_cont x).comp continuous_fst)).mul (kernel_cont a x)).mul
      (((h_cont x).comp continuous_snd).inner continuous_const)
  have hi : Integrable F OffBall.Source.haar := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, F z ∂OffBall.Source.haar) = ⟪shortWave x u,(V*connector a x*V) (shortWave x v)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← hs]
    exact resolve a x (V (shortWave x u)) (V (shortWave x v))
  have symm (p q : UnitTorus) : OffBall.Source.raw (short_time x) V (p,q) = OffBall.Source.raw (short_time x) V (q,p) := by
    change (⟪shortWave x p,V (shortWave x q)⟫_ℂ).re = (⟪shortWave x q,V (shortWave x p)⟫_ℂ).re
    rw [← hs,← inner_conj_symm,Complex.conj_re]
  change (⟪shortWave x u,(V*connector a x*V) (shortWave x v)⟫_ℂ).re = _
  rw [← he,thinLink,triple_rearrange _ _ _ symm (spareFog_swap x)]
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  have hp := spareFog_right x V hr u z.1
  have hq := spareFog_right x V hr v z.2
  rw [hp.1,hq.1]
  change (F z).re = _ * (kernel a x z).re * _
  unfold F
  rw [hs,← hp.2,← inner_conj_symm (H x z.2),hs,← hq.2,Complex.conj_ofReal]
  simp [Complex.mul_re]

theorem thinLink_bound :
    ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (x : ℝ), Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      OffBall.Source.Link (thinLink (matrixHeat G hG) x) (Real.exp x) D c := by
  obtain ⟨D,c,hD,hc,hm⟩ := OffBall.Gaussian.link_bound
  obtain ⟨B,hB,hb⟩ := OffBall.Source.edges (half_pos hc)
  obtain ⟨A,hA⟩ := fraction_bound spare_pos spare_bound (c/9)
  refine ⟨A^2*D*B^2,c/2,by positivity,half_pos hc,?_⟩
  intro G hG x hw hπ u v
  have hp := zero_le_one.trans (hA hw).large
  have h (u v) :
      |spareFog x (u,v)| ≤ (A*(Real.exp x)^2)*(Real.exp x)⁻¹^6*OffBall.Source.edge c (Real.exp x) u v := by
    refine (Complex.abs_re_le_norm (torusHeatKernel 1 (spare * radiusTime x) (u,v))).trans
      (((hA hw).bound u v).trans_eq ?_)
    rw [show 9*(c/9) = c by ring]
    unfold OffBall.Source.edge
    field_simp
    ring
  refine (OffBall.Source.triple_decay hc (Real.exp_pos _) hD (by positivity) hb
    (hm hG x hw hπ) h u v).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Alarm.Mass.Force
