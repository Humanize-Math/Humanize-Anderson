import Critical.TransitHeatQuietPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietPriorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

/-- Only cells strictly beyond the observed physical cutoff can require
a separate probability input. The possible terminal equality is included. -/
def LateCells (h : s.Room w) (k : ℕ) (D : ℝ) : Prop :=
  ∀ l < k, -β*(-w.1) ≤ s.grid.logPoint (l+1) → ∀ i,
    (supply P).real (m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l i) ≤ D

theorem before_cells (h : s.Room w) {y D : ℝ} (hy : y ≤ -β*(-w.1)) :
    h.LateCells (s.grid.firstFace y) D := by
  intro l hl ht
  exact (not_le_of_gt hl (s.grid.first_le (hy.trans ht))).elim

end Room

/-- The probability estimate transfers to every completed arc, even for
a base point at the integer boundary of a cutoff chart. -/
theorem late_activation (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) →
      h.LateCells (s.grid.firstFace y) (Real.exp (-β*A)) →
      h.Activation (s.grid.firstFace y) (Real.exp (-β*A)) := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) d hh hB hδ hu hT)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [hh₀,eventually_gt_atTop (0:ℝ)] with R hr hR
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with J hJ hj
  filter_upwards [hJ,eventually_ge_atTop M,eventually_gt_atTop (64*(2*J))]
    with A ha h₁ h₃ s w y p h hP hs hW he l hl
  by_cases hh₁ : -β*(-w.1) ≤ s.grid.logPoint (l+1)
  · exact he l hl hh₁
  have h₀ : s.grid.logPoint (l+1) < y := lt_of_not_ge
    fun hu => not_le.mpr hl (s.grid.first_le hu)
  obtain ⟨t,ht,hy⟩ := exists_between (lt_min h₀ (lt_of_not_ge hh₁))
  obtain ⟨hy,hy'⟩ := lt_min_iff.mp hy
  have ht' : s.Shot t :=
    let H := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le _)).trans ht.le)
      (hy.le.trans (p.arc.2.trans (s.grid.log_terminal _)))
    ⟨H.1,H.2⟩
  have h₄ : l < s.grid.firstFace t :=
    lt_of_not_ge fun hl' => not_le.mpr ht (ht'.arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl')))
  have h₅ : Through (s.rolling (-w.1) w.2.1) P t R :=
    fun i hi t' h ht => (s.ratio_le w i t' _).mp (hs i hi t' h (ht.trans_lt hy))
  have h₆ : ∀ᶠ u : Input in 𝓝 w, t < -β*(-u.1) :=
    (show ContinuousAt (fun u : Input => -β*(-u.1)) w by fun_prop).eventually
      (lt_mem_nhds hy')
  suffices h.Activation (s.grid.firstFace t) (Real.exp (-β*A)) from this l h₄
  refine h.activation_limit ht'.bound (Real.exp_pos _).le ?_
  refine ((dense_modes hW hj h₃ hR hP h₅).and_eventually h₆).mono ?_
  rintro u ⟨⟨g,hl',hf,hu,hc⟩,hx⟩
  obtain ⟨b⟩ := hM _ (h₁.trans hl')
  exact ⟨g,ha s le_rfl g b hl' hf hu ht' hx.le ((s.through b _ hl' hf hx).mp hc)⟩

end Gauge
end Critical.Shield.Method.Vary
