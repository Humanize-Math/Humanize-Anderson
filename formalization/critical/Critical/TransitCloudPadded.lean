import Critical.TransitHeatSurvey
import Critical.TransitCloudClosed
import Critical.TransitCloudLag
import Critical.OriginFieldRamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudPaddedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The measured prefix suffices even at the last, shorter step or at an
integer change of cutoff. All unmeasured steps are counted deterministically. -/
theorem late_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → -A/100 ≤ y → s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) →
      (ν₀).real (h.cloud (s.grid.firstFace y) n f) ≤ Real.exp (-H*A) := by
  obtain ⟨T,ht⟩ := lag_step (W:=W) (φ:=φ) (B:=B) m
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (rolling_survey W φ m hB d hH hc hT hh hδ hu)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [hh₀,eventually_gt_atTop (0:ℝ)] with R hr hR
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with J hJ hj
  obtain ⟨n,hn,h₂⟩ := hJ
  refine ⟨(2*(2^T+2)+1)^4*n+T,by positivity,?_⟩
  intro f
  filter_upwards [h₂ f,ht,account W φ m B,eventually_ge_atTop M,
    eventually_gt_atTop (64*(2*J))] with A he ha hacc h₁ h₃ s w y p h hP hx hs hW
  obtain ⟨k,hk,hv,hk',hy,hl⟩ := ha p hx
  have h₀ : Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint (k+2)) R :=
    fun i hi t h ht => (s.ratio_le w i t _).mp (hs i hi t h (ht.trans_lt hy))
  have hs₀ : (ν₀).real (h.cloud k n f) ≤ Real.exp (-H*A) := by
    refine h.cloud_closed (Real.exp_pos _).le (hacc s) (by omega) ?_
    refine (dense_modes hW hj h₃ hR hP h₀).mono ?_
    rintro u ⟨g,hl',hf,hu,hc⟩
    obtain ⟨b⟩ := hM _ (h₁.trans hl')
    have h₄ : -u.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [← hf]; exact (Nat.lt_floor_add_one _).le
    have h₅ : s.grid.logPoint (k+2) ≤ -β*(-u.1) :=
      hl.trans (mul_le_mul_of_nonpos_left
        (h₄.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)) (neg_nonpos.mpr q.beta.le))
    have h₆ : s.BeforeShot u (s.grid.logPoint (k+2)) (2*R) :=
      fun i hi t ht ht' => (s.ratio_le u i t _).mpr (hc i hi t ht ht'.le)
    exact ⟨g,(he s (s.full_trial hk) b g ⟨hl',h₄,hu⟩ hf h₅ h₆).2 k
      (by rw [s.first_full hk]; exact Nat.lt_succ_self _)⟩
  refine (measureReal_mono ?_).trans hs₀
  exact fun z hz h' => hz (Cloud.CompactPast.spill h' (by omega) hv hk')

end Gauge
end Critical.Shield.Method.Vary
