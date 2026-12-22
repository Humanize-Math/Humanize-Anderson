import PaperAlignment.PowerMicroCrop
import Critical.SpatialTotalScarcity

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem T_clusters_flagged (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q D : ℝ) (hD : 0 < D) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ H ≥ (0:ℝ), ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        Spatial.Few (supply P) (flagged (s.sample x) W s.grid.k (-β*A) D) (max 1 Q*A) H := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  let ζ : Spatial.Deep.Depth := ⟨max 1 Q,le_max_left _ _⟩
  have hζ := Spatial.Deep.depth_pos ζ
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ
      (show 0 ≤ 64*ζ.val by positivity),eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨d⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  obtain ⟨K,hK,hm,hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) d hb hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel J
  obtain ⟨H,hH,hcost⟩ := Deep.flagged_at (ζ₀:=ζ) he (by norm_num) hb d hp hT hh hK hk' hm hD
  refine ⟨H,hH,?_⟩
  filter_upwards [hJ,hcost] with A ha hc s x hx ht
  let a := s.sample x
  have hv := s.valid hx
  have hi := ha _ (s.at_length x) hv
  have hf : Face a (-β*A) a.r.k := by
    refine ⟨le_rfl,?_⟩
    have hs : a.r.logPoint a.r.k = -β*A := final_radius a
    rw [← hs]
    exact ⟨le_rfl,a.r.logPoint_mono (Nat.le_succ _)⟩
  have hu := ht.near (by linarith only [hi.large]) hi.gap hf
  have hp := hc (s.at_length x) hv hf (hi.reliable.2 _ hf.bound hu.1) hu.1
  rw [s.at_length] at hp
  exact hp

end Critical.Shield.Method.Vary.Gauge.Room
end
