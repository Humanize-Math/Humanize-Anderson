import PaperAlignment.CommonPhiLocalGaussian

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalScaledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (φ : UnitTorusMollifier)

def hot (i : Cutoff) (D r : ℝ) (x : UnitTorus) : Set Ω :=
  {ω | ∃ z, dist z x ≤ r*i.ε ∧
    D/i.ε^2 < |coupling i.strength i.ε * (φ.sample W i.ε ω z).re|}

theorem hot_tail {D : ℝ} (hD : 0 < D) :
    ∃ d > 0, ∃ T : ℝ, ∀ i : Cutoff, T ≤ i.length → i.strength ≤ 2*Real.pi →
      ∀ x : UnitTorus, ∀ r ≥ 0,
        P.real (hot W φ i D r x) ≤ (2*r+2)^4 * (1026*Real.exp (-(d*i.length))) := by
  obtain ⟨K,hK,hLip⟩ := φ.exists_lipschitz_bound
  have hb := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  let C := physicalNoiseScale φ.radius φ.bound K
  have hC : 0 < C := physicalNoiseScale_pos φ.radius_nonneg hb hK
  let k := D/(66*C*(2*Real.pi))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k^2,sq_pos_of_pos hk,max (1/k^2) (2*(φ.radius+3)),?_⟩
  intro i hi hs x r hr
  let u := k*Real.sqrt i.length
  have hu : u^2 = k^2*i.length := by unfold u; rw [mul_pow,Real.sq_sqrt i.length_pos.le]
  have hu' : 1 ≤ u := by
    have hp : 0 < u := mul_pos hk (Real.sqrt_pos.mpr i.length_pos)
    have h₀ := (div_le_iff₀' (sq_pos_of_pos hk)).mp ((le_max_left _ _).trans hi)
    nlinarith only [hp,hu,h₀]
  have he : i.ε ≤ 1 := by
    rw [←show Real.exp (-i.length) = i.ε from by
      rw [Real.exp_neg,show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
        one_div,inv_inv]]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr i.length_pos.le)
  have hc : 2*(φ.radius+3) < Real.exp i.length :=
    ((le_max_right _ _).trans hi).trans_lt (by linarith only [Real.add_one_le_exp i.length])
  rw [show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
    lt_div_iff₀ i.positive,mul_comm _ i.ε] at hc
  let ξ (z : UnitTorus) (ω : Ω) : ℝ := (φ.sample W i.ε ω z).re
  have hξ (z : UnitTorus) : ξ z =ᵐ[P]
      W.evaluate (microscopicNoiseTest i.positive φ.radius_nonneg φ.smooth.continuous.measurable
        φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W i.positive z] with ω hω
    simpa [ξ] using congrArg Complex.re hω
  have ht := local_tail i.positive he φ.radius_nonneg hb hK hc W
    φ.smooth.continuous.measurable φ.support φ.bounded hLip ξ
    (fun ω => Complex.continuous_re.comp (φ.sample W i.ε ω).continuous) hξ u hu' x hr
  rw [hu] at ht
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans ht)
  rintro ω ⟨z,hz,hz'⟩
  refine ⟨z,hz,?_⟩
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hg' : coupling i.strength i.ε ≤ (2*Real.pi)/Real.sqrt i.length :=
    div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_pos hg] at hz'
  have hh : (2*Real.pi)/Real.sqrt i.length * (66*(C/i.ε^2)*u) = D/i.ε^2 := by
    unfold u k
    field_simp [Real.pi_ne_zero,hC.ne',(Real.sqrt_pos.mpr i.length_pos).ne',i.positive.ne']
    <;> ring
  change 66*(C/i.ε^2)*u < |ξ z ω|
  apply lt_of_mul_lt_mul_left _ (hg.le.trans hg')
  rw [hh]
  exact hz'.trans_le (mul_le_mul_of_nonneg_right hg' (abs_nonneg _))

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
