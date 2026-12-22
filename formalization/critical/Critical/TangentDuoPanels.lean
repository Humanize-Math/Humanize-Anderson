import Critical.TangentDuoFlat
import Critical.TangentThermalPreapplied
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoPanelsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


def FlatOld (c : ℝ) (r : ℕ) : Prop :=
  Regime C N θ → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H → ∀ {j : ℕ} (hj : j+2 ≤ endIndex) {i : ℕ} (hi : i ≤ j),
    j ≤ i+r →
    d.Scalable X H c → ∀ {l : ℕ} (hl : l ≤ s.grid.k), indices (j+1) ≤ l →
      ∀ {t : ℝ} (ht : t ∈ s.grid.arc l), t ∈ Icc (rtime (j+1)) (rtime (j+2)) →
      ∀ (p : Ends) {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (ν₀).restrict ((h₀).safe l) →
      let hi' : i ≤ endIndex := hi.trans (by omega)
      (∀ᵐ z ∂μ, d.absent hi' l t p z) →
      Capped μ 128 (d.oldMark hi' X ((h₀).contact hl ht) p)
        (A^(oldPower r)*H/(radiusTime t)^3)

theorem flat_old (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) (r : ℕ), d.FlatOld (C:=C) c r := by
  obtain ⟨B₀,D,γ,_,_,hγ,h⟩ := earlier q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and ((cross_small hγ c D).and (thin_large.and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),eventually_ge_atTop B₀]
    with N hn hn' hn''
  intro A θ M C s w d r hr X H hf j hj i hi hi' hs l hl hu t ht h₁ u μ _ hμ hi₁ hv
  obtain ⟨h₂,h₃,h₄,hβ⟩ := h₀' A (hn.trans d.fit.low)
  have hh : t ≤ -A/100 := by
    have he := ((Real.le_log_iff_exp_le (d.fit.pos hj)).mp h₁.2).trans (d.fit.brackets hj).2
    exact (Real.exp_le_exp.mp he).trans (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) d.fit.width.le))
  have hl' : level s N θ i ≤ l :=
    (d.level_le (Nat.le_of_succ_le hj) (Nat.le_succ_of_le hi) hr).trans hu
  have ha : 2 ≤ A := by linarith only [hn'.trans d.fit.low]
  obtain ⟨hs₁,hs₂⟩ := d.fee_ratio hr hj hi hi' h₁
  have he := h d hi₁ X hs (h₂ s) hβ ha hl' hl ht (d.narrow hn' hj h₁.2) (h₄ hh) hs₁ u
    (hμ.trans (Measure.restrict_mono (Shot.later_safe d.room.self_of_nhds hl') le_rfl)) hv
  have hD := hf.all (r+1) i hi₁
  rw [d.reading_charge i hi₁] at hD
  have hH := hf.nonneg
  have ha₁ : radiusTime t ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (d.narrow hn' hj h₁.2).1
  have hx := s.scheduled d.fit d.small hi₁
  have ht' : (d.site hi₁).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(Real.log (radius N A θ i))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ((h₂ s).2.2 d.room.self_of_nhds hx.bound hx.arc).start
  exact he.mono (reduced_price (hn''.trans d.fit.low) ha (d.site hi₁).positive
    (Alarm.Mass.pos t) ha₁ hH (d.charge_nn _ X) hD (h₃ (d.site hi₁).positive ht') hs₂)

theorem flat_seed_limit (h : Regime C N θ) (hf : d.FlatScale X H) (hj : j+2 ≤ endIndex)
    {r : ℕ} (hi : j < r)
    (ha : seedFactor q B ≤ A) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends) (z : ℕ → Ω) :
    let a := (h₀).contact hl ht
    ‖seedMark N A θ w X a p z‖ ≤ A^(oldPower r)*H/(radiusTime t)^3 := by
  intro a
  have hs : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hh : a.S ≤ 1 := (h₀).observation_time hl ht
  have hm : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime := (h₀).bounded hl (restore W z)
  have he := seed_propagate N A θ w X a p z hh hm (heat_source a hh)
  rw [hs] at he
  let v := forward (r₀) w.2.1.2.1 X
  have hl' : ‖Trajectory.Body.kinetic v.2.1‖ ≤ A^9 * H :=
    (le_add_of_nonneg_left (show 0 ≤ ‖v.1‖ + s.startTime*‖v.2.1.1‖ + ‖v.2.1.2.1‖ by
      have := s.startTime_pos
      positivity)).trans hf.initial
  have hs' := hf.nonneg
  have hp := q.beta
  have hb := s.pos
  have he' : (4/β^2*heatPeak^2)*8*(β+q.setup.potential/s.startTime*radiusTime t+1) ≤
      A*A^(historyWidth r) := by
    refine (mul_le_mul_of_nonneg_left (d.microscopic_cost h hj hi hu) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le _)
  refine he.trans (div_le_div_of_nonneg_right
    ((mul_le_mul he' hl' (norm_nonneg _) (by positivity)).trans ?_) (pow_nonneg (Alarm.Mass.pos t).le _))
  rw [←mul_assoc,←pow_succ',←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
    (by unfold historyWidth oldPower;omega)) hs'

variable {r n : ℕ} {t : ℝ}

theorem flat_panel_price (he : d.Sound n r) (ho : d.FlatOld (C:=C) c (2*n*r))
    (h : Regime C N θ) (hX : d.FlatScale X H) (hj : j+1 < endIndex)
    (ha : seedFactor q B ≤ A)
    (hl : l ≤ s.grid.k) (hl' : indices (j+1) ≤ l)
    (ht : t ∈ s.grid.arc l) (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) (p : Ends) :
    d.Scalable X H c → d.LateEntry X hj n r H hl ht p →
    ∀ k : Fin (2*n*r+1), Capped ((ν₀).restrict (d.panelEvent hj n r l t p k)) 16
      (d.testedMark X (lagged hj) hl ht p)
      (A^(oldPower (2*n*r))*H/(radiusTime t)^3 + Real.exp (A/4000)*H/(radiusTime t)^3) := by
  intro hs hf k
  let S := d.panelEvent hj n r l t p k
  let a := (h₀).contact hl ht
  have hS : MeasurableSet S := d.panel_meas hj he hl t p k
  have hY : S ⊆ (h₀).safe l := by
    unfold S panelEvent
    dsimp only
    split_ifs
    · exact Set.diff_subset
    · exact inter_subset_left.trans Set.diff_subset
  by_cases hk : j < 2*n*r
  · have hprice (w' : ℕ → Ω) := d.flat_seed_limit h hX hj hk ha hl ht hu p w'
    have hpos : 0 ≤ A^(oldPower (2*n*r))*H/(radiusTime t)^3 :=
      (norm_nonneg _).trans (hprice (Classical.arbitrary (ℕ → Ω)))
    have hh : Capped ((ν₀).restrict S) 128 (seedMark N A θ w X a p)
        (A^(oldPower (2*n*r))*H/(radiusTime t)^3) := by
      exact ⟨_,(Bound.constant (μ:=ν₀) (x:=_) (Real.norm_of_nonneg hpos).le).mono_measure
        Measure.restrict_le_self, .of_forall hprice⟩
    refine priced_difference hS hh ?_ (fun _ hz => d.seed_split X (lagged hj) hl ht p (hY hz))
    simpa only [S,panelEvent,if_pos hk] using hf.1 hk
  let i := j-k.val
  have hi : i ≤ j := Nat.sub_le _ _
  have hi' : j ≤ i+2*n*r := by unfold i;omega
  have hj' : i ≤ endIndex := hi.trans (by omega)
  have he' : S = ((h₀).safe l \ d.outage n r) ∩ {z | d.absent hj' l t p z} := by
    simp only [S,panelEvent,if_neg hk,i]
  have hw : ∀ᵐ z ∂((ν₀).restrict S), d.absent hj' l t p z := by
    filter_upwards [ae_restrict_mem hS] with w' hw
    rw [he'] at hw
    exact hw.2
  have hp := ho h hX hj hi hi' hs hl hl' ht hu p
    (Measure.restrict_mono hY le_rfl) hw
  refine priced_difference hS hp ?_ (fun _ hz => d.old_split hj' X (lagged hj) hl ht p (hY hz))
  rw [he']
  exact hf.2 (le_of_not_gt hk) i hi hi'

def FlatPanels (n r : ℕ) : Prop :=
  Regime C N θ → d.Sound n r → 2 ≤ θ*r →
    ∀ {X : TangentV} {H : ℝ} {j : ℕ} (hj : j+1 < endIndex), d.FlatScale X H →
    d.Scalable X H (2*historyExponent m+60) →
    d.LateStrip X hj n r H → d.RoughStrip X hj H

theorem flat_panels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (n r : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.FlatPanels (C:=C) n r := by
  obtain ⟨γ,_,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (hy.and ((paid_panels (2*n*r)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    flat_old W φ m B (2*historyExponent m+60),eventually_ge_atTop (seedFactor q B)] with N hN hn ho ha
  intro A θ M C w s d h he hr X H j hj hX hs hf l hl t hx hu h₁ p
  have hh := hX.nonneg
  obtain ⟨hw,hp,hk,hβ⟩ := h₀' A (hN.trans d.fit.low)
  have hc := hp d.room.self_of_nhds h₁ hx (hw s) (d.narrow hn hj hu.2)
  have hbad := hs.cloud_slot (lagged hj) h₁ hx (hw s) hβ hc p he.1 he.2 hh
  have hprice := d.flat_panel_price he (ho (C:=C) d (2*n*r)) h hX hj
    (ha.trans d.fit.low) h₁ hl.1 hx hu p hs (hf l hl t hx hu p)
  have hgood := covered_slots (E:=d.outage n r) (d.panelEvent hj n r l t p)
    (d.panel_meas hj he h₁ t p) hprice (by
      intro z hz hne
      refine d.panel_exists h hj (by linarith only [hn]) hr hl.2 hx hu p hz ?_
      by_contra hf'
      exact hne (by simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem hf']))
  have h₂ : radiusTime t ≤ 1 := by
    have hu := d.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  refine (hgood.split hbad (by decide) ?_).mono (hk hh (Alarm.Mass.pos t) h₂)
  filter_upwards with z
  by_cases hz : z ∈ d.outage n r
  · rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Set.indicator_of_mem (Set.mem_compl hz)]
  exact le_add_of_nonneg_right (norm_nonneg _)

end Board
end Gauge
end Critical.Shield.Method.Vary
