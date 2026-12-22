import PaperAlignment.PrefixSmallPrice
import PaperAlignment.PowerMicroEndPrice

/-! Earlier slots are only needed if their upper endpoint precedes the
observation. This also covers the outgoing side of the final change. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
variable [HeatRatio]

theorem prefix_assembled_entries {a : Course (Space Ω) m}
    (ho : AdmissibleRecord W φ q m 2 B J a) (hmv : MovingProbes m)
    (hj : j ≤ a.r.k) (ht : t ∈ a.r.arc j) (he : t ≤ a.r.logPoint a.r.k)
    (hw : a.r.logPoint 0 ≤ t-Real.log thermalSpan/2)
    (hr : ∀ i, i ≤ a.r.k → t ∈ a.r.arc i → ∀ z f, unitTorusL2Conjugation (courseField a i t z f) =
      courseField a i t z (unitTorusL2Conjugation f))
    {n : ℕ} (hn : 0 < n) (ha : 1 ≤ A)
    (hs : Arc.Scale.price A n ≤ 1) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : ∀ i < a.r.k, a.r.logPoint (i+1) ≤ t → LowerSlot (supply P) (PointCut.pulseField a i)
      (Real.exp (a.r.logPoint (i+1))) A D heatRatio 8)
    {σ : ℝ} (hσ : 0 < σ) (hσ' : σ = radiusTime t*heatRatio)
    (hV : ∀ i < a.r.k, t ∈ a.r.arc i →
      Arc.Entries (supply P) n hσ (Real.exp t) (courseField a i t) (C*Arc.Scale.price A n)) :
    Arc.Entries (supply P) n hσ (Real.exp t) (courseField a j t)
      ((4*(C+D))*Arc.Scale.price A n) := by
  rcases hj.eq_or_lt with hh | hh
  · have het : t = a.r.logPoint j := le_antisymm (he.trans_eq (by rw [hh])) ht.1
    cases j with
    | zero =>
      have hlog := Real.log_pos ((by norm_num : (1:ℝ) < 2).trans_le thermalSpan_two)
      linarith only [het,hlog,hw]
    | succ i =>
      have hi : i < a.r.k := hh.le
      have hpr : t ∈ a.r.arc i := by rw [het]; exact a.r.arc_right i
      exact post_entries ho hmv hi het hr hn ha hs hC hD (hl i hi het.ge) hσ hσ' (hV i hi hpr)
  · have hP := (Arc.Scale.pos ha n).le
    exact (hV j hh ht).mono (Real.exp_pos _) (mul_nonneg hC hP)
      (mul_le_mul_of_nonneg_right (by linarith only [hC,hD]) hP)
end Critical.Shield.Method.Vary.Gauge.Room
end


noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
variable [HeatRatio]
variable {rates : Contact.Rates} {e : TailRange}

theorem prefix_fresh (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℝ in atTop,
    ∀ {a : Course (Space Ω) m}, a.i.length = A → ∀ {R : ℝ},
      AdmissibleRecord W φ q m 2 B J a → Inward a P R (rates.height φ β J) →
      a.r.logPoint a.r.k = -β*A →
      ∀ {j : ℕ} (hj : j ≤ a.r.k) {t : ℝ}, t ∈ a.r.arc j → t ≤ -β*A → Through a P t R →
      a.r.logPoint 0 ≤ t-Real.log thermalSpan/2 →
      (∀ i, i ≤ a.r.k → t ∈ a.r.arc i → ∀ z f, unitTorusL2Conjugation (courseField a i t z f) =
        courseField a i t z (unitTorusL2Conjugation f)) →
      Arc.Entries (supply P) (2*orderAt A)
        (show 0 < radiusTime t*heatRatio by have := Alarm.Mass.pos t; have := heatRatio_pos; positivity)
        (Real.exp t) (courseField a j t) (C*Arc.Scale.price A (2*orderAt A)) := by
  obtain ⟨C,hC,hh⟩ := entries_ratio hc hz hmv hm
  obtain ⟨D,hD,hd⟩ := PointCut.pulse_lower heatRatio_pos W φ m (2+1) B hm
  refine ⟨4*(C+D),by positivity,?_⟩
  filter_upwards [hh,hd,pressure_cap,eventually_ge_atTop (1:ℝ)] with A hA hl hs hn a ha R hx hi he j hj t ht hu hf hw hr
  have hn' := Nat.mul_pos (by decide : 0 < 2) (orderAt_pos (zero_lt_one.trans_le hn))
  refine prefix_assembled_entries hx hmv hj ht (hu.trans_eq he.symm) hw hr hn' hn hs hC.le hD ?_ _ rfl ?_
  · intro i hi' hy
    have hpre := (seen_prefix hi hf (show i+1 ≤ a.r.k from hi') hy).2
    intro t₀ ht₀ ha₀ hb₀
    exact hl hx.origin ha i hi' hpre 8 ht₀ ha₀ hb₀
  intro i hi' hti
  obtain ⟨hu',hpre⟩ := seen_prefix hi hf hi'.le hti.1
  have ho : PointCut.BeforeRecord W φ m B J rates a i :=
    ⟨hx,fun l h => hpre l (h),fun l h => hu' l (h)⟩
  exact hA ha hi' ho hti hw _ hn'
end Critical.Shield.Method.Vary.Gauge.Room
end


noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Board Board.Green Tangent.Even Alarm.OffBall.Source
open private tube_ratio turn_begin from PaperAlignment.PowerSigmaTurnHead
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [HeatRatio]
variable {rates : Contact.Rates} {e : TailRange}

theorem prefix_total (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℝ in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {R : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R (rates.height φ β J) →
      ∀ {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      t ≤ -β*A → Through (s.sample x) P t R → s.grid.logPoint 0 ≤ t-Real.log thermalSpan/2 →
      ∀ p : UnitTorus × UnitTorus,
      Bound ν₀ (2*orderAt A) (fun z => physicalHeatSmoothedKernel (ratioCold (h.contact hj ht))
        ((h.contact hj ht).field z) p)
        (Arc.weight (Real.exp t) p.1 p.2*(C*Arc.Scale.price A (2*orderAt A)/(Real.exp t)^6)) := by
  obtain ⟨C,hC,hh⟩ := prefix_fresh hc hz hmv hm
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with A hA hn s x h R hx hi j hj t ht hu hf hs p
  have hg : j ≤ (s.sample x).r.k ∧ t ∈ (s.sample x).r.arc j := by
    rw [← h.pulse_sample]
    exact ⟨hj,ht⟩
  have he : (s.sample x).r.logPoint (s.sample x).r.k = -β*A := final_radius (s.sample x)
  have hp := hA (s.at_length x) (s.valid hx) hi he hg.1 hg.2 hu hf (turn_begin s x hs)
    (fun i hi' ht' => actual_real (s:=s) (x:=x) hx ⟨hi',ht'⟩)
  rw [← h.pulse_sample] at hp
  let l := 2*orderAt A
  have hl : 0 < l := Nat.mul_pos (by decide : 0 < 2) (orderAt_pos s.pos)
  refine tube_ratio (a:=h.contact hj ht) (S:=radiusTime t) (p:=p) (l:=l)
    (by have := Alarm.Mass.pos t; have := heatRatio_pos; positivity)
    (h.true_arc_time hj ht) ?_
  exact pulse_bound (h.pulse_actual hj ht hp) hl (Real.exp_pos _)
    (mul_nonneg hC.le (Arc.Scale.pos hn l).le) (h.contact hj ht).field_meas p.1 p.2
end Critical.Shield.Method.Vary.Gauge.Room
end
