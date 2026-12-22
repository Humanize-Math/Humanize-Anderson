import Critical.TransitHeatPassage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSurveyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The probability and the one-cell activation bound are simultaneous
along the actual pre-insertion prefix. The mesh length can vary with
the parameter, provided the clipping integer remains the same. -/
theorem rolling_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y)
      (_g : Gauge W φ m B (-w.1)) (h : s.Room w),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ → y ≤ -β*(-w.1) → s.BeforeShot w y R →
      h.Activation (s.grid.firstFace y) (Real.exp (-β*A)) ∧ ∀ k < s.grid.firstFace y,
        (ν₀).real {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n f A} ≤
          Real.exp (-H*A) := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) d hB hT).and
    (all_inward W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  filter_upwards [hin] with R hr
  have hl := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hl.eventually hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel (2*J)
  obtain ⟨n,hn,hp⟩ := cloud_seen W φ m he hB d hH hc hT hh hK hk' hm
  refine ⟨n,hn,?_⟩
  intro f
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hJ.and (hp f))
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (20*V/β)]
    with A ha h₀ s w y p g h hw hf hy hs
  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp h₀
  obtain ⟨hi,hc⟩ := ht _ (ha.trans hw.1)
  have he := hi _ (g.at_length _) (g.valid hw.2.2)
  obtain ⟨h₁,h₂⟩ := h.passage p g hw hf hv hy hs he
  refine ⟨h₁,?_⟩
  intro k hk
  obtain ⟨hq,hk',_⟩ := same_faces s p g hf hy
  have hu := hc g (w := w) (hk.le.trans (hq.trans_le hk'))
    (recorded_cloud g w (h₂ k hk)) (h.aligned g hf) rfl
  refine (measureReal_mono ?_).trans (hu.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hw.1 (neg_nonpos.mpr hH))))
  intro z hz' hgood
  exact hz' (h.history_before p g hw.1 hf hy hk hgood)


end Gauge
end Critical.Shield.Method.Vary
