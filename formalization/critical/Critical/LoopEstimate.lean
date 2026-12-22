import Critical.LoopOriginal
import Critical.LoopTen

/-! Reconstruction of both lower expansions and the trace test.
Only the errors of the measured finite polynomials and the radial
observations are required. The constants are independent of the run. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

def OriginalEstimate (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (N K δ : ℝ) : Prop :=
  ∀ {M β J : ℝ} {e : Endpoint} {x : Body}, N ≤ M → β ≤ 1 →
    Body.Safe β J M x → Body.AtPoint e M x → OriginalReading m W e x K N δ →
    LowerReading m e x K N δ

theorem original_estimate (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ K₀ : ℝ, ∀ᶠ N in atTop, ∀ K ≥ K₀, ∀ δ ∈ Ioc (0:ℝ) (1/100),
      K*N^(-δ) ≤ 1 → OriginalEstimate m W N K δ := by
  obtain ⟨B,hB⟩ := uniform_part m
  obtain ⟨C,hC,h⟩ := Difference.uniform_probes m
  refine ⟨max (Difference.reserve C)
    (256 * max (6*Return.allowance m B) (6*(4+|B|))),?_⟩
  filter_upwards [hB,h,eventually_ge_atTop (4096^2:ℝ),eventually_ge_atTop (8*m.radius)]
    with N hz ht hn hx
  intro K hk δ hd hr M β J e x hm hb hs he hw
  obtain ⟨hc,hu⟩ := max_le_iff.mp hk
  obtain ⟨ha,hk'⟩ := max_le_iff.mp
    (show max (6*Return.allowance m B) (6*(4+|B|)) ≤ K/256 by linarith only [hu])
  have hK : 0 ≤ K := by linarith only [hk',abs_nonneg B]
  have h₀ : 0 < N := by linarith only [hn]
  have hN : 4096 ≤ N := by linarith only [hn]
  have h₁ := hm.trans_eq he.length.symm
  obtain ⟨hq,he',_⟩ := he.bounds hs hb h₀ hm
  obtain ⟨i,Q,Z,hi,hQ,hf,hv,hm'⟩ := hw.finite
  have hl := Outer.finite_low m W i hN hx h₁ hw.times hi hQ hf
  have hg := hs.strip_cube h₀ hm
  obtain ⟨_,hc'⟩ := hz h₁ hw.times hd.2 hQ hg e.hD he' he.leading
  have h₃ := cubic_of_low hn h₁ hd.1 hd.2 hk' hw.times hq he'
    (hc'.trans (by linarith only [mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg h₀.le (-δ))])) hl
  have hp := ht h₁ hw.times hw.upper hd.2 hQ
  have hh := tensor_remainder hN hx h₁ hi hQ hm'
  exact ⟨hw.times,⟨Q,hQ,low_mono hK h₀ hl⟩,
    hp.test hN hd.2 hC hc hr hq he' h₃.close hg he.leading hv hh,hw.observe⟩

end Critical.Trajectory
