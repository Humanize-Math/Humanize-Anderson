import Critical.TransitEndRMS
import Critical.AlarmBridgeFourth

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm Spatial Reset MeanPath Decay
variable {δ B C D t s n H : ℝ}

theorem top_fourth {u : UnitTorusL2} (hs : 0 < s) (ht : 0 < t) (hn : 0 < n)
    (hu : t/n^2 ≤ 1) (hts : t ≤ s) (hh : s ≤ H^2*t) (hH : 0 ≤ H)
    (hc : 0 ≤ C) (hD : Maximal D)
    (he : RMS (((s:ℂ)⁻¹) • u) (Real.sqrt s) C) (h : ‖u‖ ≤ s/δ) :
    fourth (Sync.heat ht hn u) ≤
      (s^2*((D*n^4+25^4*(H^4*C))/δ))^2 := by
  let v := (s:ℂ)⁻¹ • u
  have ha (x : UnitTorus) :
      (∫ y in Metric.ball x (Real.sqrt t), ‖v y‖^2 ∂ν₀) ≤
        (25*Real.sqrt t)^4*(H^4*C) := by
    refine (setIntegral_mono_set (Lp.memLp v).norm.integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h =>
        Metric.ball_subset_ball (Real.sqrt_le_sqrt hts) h)).trans ((he x).trans ?_)
    have hx : Real.sqrt s ≤ H*Real.sqrt t :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,Real.sq_sqrt ht.le];exact hh⟩
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 4) hc).trans ?_
    rw [mul_pow,mul_pow,show H^4*Real.sqrt t^4*C = Real.sqrt t^4*(H^4*C) by ring,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have he' : ∀ᵐ x ∂ν₀, ‖Sync.heat ht hn u x‖ ≤ s*(D*n^4+25^4*(H^4*C)) := by
    have hh' := hD ht hn hu v ha
    unfold v at hh'
    rw [map_smul] at hh'
    filter_upwards [hh',Lp.coeFn_smul ((s:ℂ)⁻¹) (Sync.heat ht hn u)] with x hx h'
    rw [h',Pi.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ hs] at hx
    exact hx
  refine (heat_fourth_le ht hn u h he').2.trans_eq ?_
  ring

/-- At every radius within a fixed polynomial factor of the last one,
the smoothed response satisfies a deterministic fourth moment estimate. -/
theorem end_fourth (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → 2*Real.pi*Real.sqrt s ≤ 1 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
      {G : KineticMatrix} (hG : matrixCube G (1/8)),
      b.ref.D = (matrixKinetic G hG).D → Prepared (b.V ω) (Real.sqrt s) B →
      ∀ p : Stage Screen.iso (b.A ω) s δ, ∀ {t n H : ℝ} (ht : 0 < t) (hn : 0 < n),
        t/n^2 ≤ 1 → t ≤ s → s ≤ H^2*t → 0 ≤ H →
        fourth (Sync.heat ht hn (p.R zeroMode)) ≤ (s^2*((D*n^4+25^4*(H^4*C))/δ))^2 := by
  obtain ⟨C,hC,h⟩ := end_rms hd hB
  obtain ⟨D,hD,hy⟩ := heat_rms
  refine ⟨C,D,hC,hD,?_⟩
  intro s hs hs' hπ Ω _ b ω G hG href hprep p t n H ht hn hu hts hh hH
  have hx := h (Real.sqrt_pos.mpr hs) (Real.sqrt_le_iff.mpr
    ⟨zero_le_one,by simpa using hs'⟩) hπ b ω hG href hprep
  rw [Real.sq_sqrt hs.le] at hx
  refine top_fourth hs ht hn hu hts hh hH hC hy (hx p) ?_
  exact (p.R.le_opNorm _).trans (by rw [zeroMode_unit,mul_one]; exact p.inverse_bound hd)

end Critical.Shield.Method
