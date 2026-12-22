import Critical.AnnulusBallClosed

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallUniformInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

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

def Room.RawCells (h : s.Room w) (j : ℕ) (κ H : ℝ) :=
  ∀ l < j, s.buffer ≤ κ*Real.sqrt (s.grid.t (l+1)) →
    Crop W (s.grid.pos (l+1)) (h.mask l) κ A H

theorem Room.RawCells.charge {κ H : ℝ} {h : s.Room w} (hr : h.RawCells j κ H)
    {l : ℕ} (hl : l < j) (hb : s.buffer ≤ κ*Real.sqrt (s.grid.t (l+1)))
    (i : Fin (s.grid.tiles l).n) (x : UnitTorus) {E : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (Metric.closedBall x (κ * Real.sqrt (s.grid.t (l+1))))).space] E) :
    (ν₀).real (h.alarmCell l i ∩ E) ≤ Real.exp (-κ*A)*(ν₀).real E + Real.exp (-H*A) := by
  rw [h.alarmCell_eq]
  exact hr l hl hb i x E he

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- At every mesh parameter, even when the integer clipping level
changes, the noise inside an arbitrary small ball may be revealed. -/
theorem raw_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → y ≤ -β*(A+1) → s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) →
      h.RawCells (s.grid.firstFace y) κ H := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (crop_rolling W φ m hB d hH hc hT hh hδ hu)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [hh₀,eventually_gt_atTop (0:ℝ)] with R hr hR
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with J hJ hj
  obtain ⟨κ,hκ,h₂⟩ := hJ
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h₂,account W φ m B,eventually_ge_atTop M,eventually_gt_atTop (64*(2*J))]
    with A he hacc h₁ h₃ s w y p h hP hx hs hW l hL hb
  have h₀ : s.grid.logPoint (l+1) < y := lt_of_not_ge
    fun hu => not_le.mpr hL (s.grid.first_le hu)
  obtain ⟨t,ht,hy⟩ := exists_between h₀
  have ht' : s.Shot t :=
    let H := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le _)).trans ht.le)
      (hy.le.trans (p.arc.2.trans (s.grid.log_terminal _)))
    ⟨H.1,H.2⟩
  have h₄ : l < s.grid.firstFace t :=
    lt_of_not_ge fun hl' => not_le.mpr ht (ht'.arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl')))
  have h₀ : Through (s.rolling (-w.1) w.2.1) P t R :=
    fun i hi z h hz => (s.ratio_le w i z _).mp (hs i hi z h (hz.trans_lt hy))
  refine h.crop_closed (hacc s) (hL.trans_le p.bound) ?_
  refine (dense_modes hW hj h₃ hR hP h₀).mono ?_
  rintro u ⟨g,hl',hf,hu,hc⟩
  obtain ⟨b⟩ := hM _ (h₁.trans hl')
  have h₇ : -u.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [← hf]; exact (Nat.lt_floor_add_one _).le
  have h₅ : t ≤ -β*(-u.1) :=
    (hy.le.trans hx).trans (mul_le_mul_of_nonpos_left
      (h₇.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)) (neg_nonpos.mpr q.beta.le))
  have h₆ : s.BeforeShot u t (2*R) :=
    fun i hi z ht hz => (s.ratio_le u i z _).mpr (hc i hi z ht hz.le)
  exact ⟨g,he s ht' b g ⟨hl',h₇,hu⟩ hf h₅ h₆ l h₄ hb⟩

end Gauge
end Critical.Shield.Method.Vary

