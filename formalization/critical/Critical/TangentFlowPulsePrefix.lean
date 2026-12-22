import Critical.TangentFlowPulseMatch
import Critical.TangentFlowPulseAmbient
import Critical.JointCellPrior

/-! Gaussian-size moments for the genuine heated field on every observed prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulsePrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}

theorem pulse_play (h : s.Room w) (j : ℕ) (z : Space Ω) :
    (h.play j j).V (h.deck j z) = (h.stage j).V z := by
  cases j with
  | zero => rfl
  | succ k =>
    exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 (k+1) z k (Nat.le_succ k) (fun _ => true)

theorem pulse_deck (h : s.Room w) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (z : Space Ω) :
    (h.readTape hj hy).field (h.deck j z) = courseField (s.fixedCourse h.pos w.2.1) j y z := by
  let a := h.readTape hj hy
  have he : a.b.V (h.deck j z) = (h.stage j).V z := h.pulse_play j z
  have ht : -a.s = y := neg_neg y
  have hf := (a.arc_field (h.deck j z)).symm
  rw [ht,arcPotential,he] at hf
  exact hf

private theorem map_entries {Z U V : Type} [MeasurableSpace Z] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure U} {ν : Measure V} {f : U → Z} {g : V → Z}
    (hf : Measurable f) (hg : Measurable g) (he : μ.map f = ν.map g) (Y : Z → Op)
    (hy : ∀ t, Measurable fun u => Y u t)
    {p : ℕ} {t r D : ℝ} {hs : 0 < t} (hu : Arc.Entries ν p hs r (Y ∘ g) D) :
    Arc.Entries μ p hs r (Y ∘ f) D := by
  intro x v
  let T (u : Z) := |‖physicalHeatSmoothedKernel hs (Y u) (x,v)‖|^p
  have hm : Measurable T := (Arc.meas_kernel hy hs x v).norm.abs.pow_const _
  have hp := hu x v
  change Integrable (T ∘ f) μ ∧ (∫ z, T (f z) ∂μ) ≤ _
  rw [← integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    ← integral_map hf.aemeasurable hm.aestronglyMeasurable,he,
    integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable,
    integral_map hg.aemeasurable hm.aestronglyMeasurable]
  exact hp

theorem pulse_entries (h : s.Room w) (g : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j) (ht : y < -β*(-w.1))
    {p : ℕ} {t r D : ℝ} {hs : 0 < t}
    (hu : Arc.Entries (supply P) p hs r (courseField (g.sample w.2.1) j y) D) :
    Arc.Entries ν₀ p hs r (h.contact hj.le hy).field D := by
  let a := h.readTape hj.le hy
  let Y := m.restoredTape W φ h.data.i s.grid j
  have hm' : Measurable Y := m.restoredTape_meas W φ h.data.i s.grid j
  have he : (ν₀).map Y = (supply P).map (h.deck j) :=
    m.restore_law W φ h.data.i s.grid j
  have hx : (h.contact hj.le hy).field = a.field ∘ Y :=
    funext (h.pulse_field hj.le hy)
  have hy' : courseField (g.sample w.2.1) j y = a.field ∘ h.deck j :=
    by
      rw [← (h.pulse_arc g hl hf hj hy ht).2.2]
      exact funext (fun z => (h.pulse_deck hj.le hy z).symm)
  rw [hx]
  rw [hy'] at hu
  exact map_entries hm' (h.deck_measurable j) he a.field a.field_meas hu

theorem pulse_bound {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → Op} {p : ℕ} {σ r C : ℝ} {hs : 0 < σ}
    (hu : Arc.Entries μ p hs r V C) (hp : 0 < p) (hr : 0 < r)
    (hc : 0 ≤ C) (hm : ∀ f, Measurable fun u => V u f) (x z : UnitTorus) :
    Bound μ p (fun u => physicalHeatSmoothedKernel hs (V u) (x,z))
      (Arc.weight r x z*(C/r^6)) := by
  have hh := hu x z
  unfold Arc.Moment at hh
  simp only [abs_norm] at hh
  exact Bound.of_moment hp.ne' (mul_nonneg (Arc.weight_pos hr x z).le (by positivity))
    (Arc.meas_kernel hm hs x z).aestronglyMeasurable hh.1 hh.2

theorem prefix_entries (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {a : Course (Space Ω) m}, a.i.length = M → ∀ {j : ℕ}, j < a.r.k →
      ObservedRecord W φ q m 2 B J rates a j →
      ∀ {y : ℝ}, y ∈ a.r.arc j → PointCut.Entry (supply P) (courseField a j y) y M C := by
  obtain ⟨K,C,hK,hC,hh⟩ := PointCut.prior_entries W φ m 2 B J e hz
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hc K hK,(tendsto_roughThreshold_atTop_zero e.f 4).eventually
    (ge_mem_nhds e.top)] with M h₁ h₂ h₃ a ha j hj ho y hy
  obtain ⟨he,hp,hb⟩ := ho
  have h₄ := (h₂ a ha he j hj.le y hy
    ⟨fun i hi => hb i (by omega),fun t ht _ => hb j (by omega) t ht,
      (hb j (by omega) y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩ hp).2
  exact h₁ ha he h₃ hj hp hy le_rfl h₄

theorem prefix_heat (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (g : Gauge W φ m B (-w.1)), -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    ∀ {j : ℕ} (hj : j < s.grid.k), ObservedRecord W φ q m 2 B J rates (g.sample w.2.1) j →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc j), y < -β*(-w.1) →
      ∀ p : ℕ, 0 < p → ∀ x z, Bound ν₀ p (fun u =>
        physicalHeatSmoothedKernel (Force.peeling y) ((h.contact hj.le hy).field u) (x,z))
        (Arc.weight (Real.exp y) x z*(C*Arc.Scale.price M p/(Real.exp y)^6)) := by
  obtain ⟨C,hC,hh⟩ := prefix_entries hc hz
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with M hM hn
  intro A s w h g he hl hf j hj ho y hy ht p hp x z
  obtain ⟨hk,hy',_⟩ := h.pulse_arc g hl hf hj hy ht
  have ht' := hM ((g.at_length w.2.1).trans he) hk ho hy' p hp
  exact pulse_bound (h.pulse_entries g hl hf hj hy ht ht') hp (Real.exp_pos _)
    (mul_nonneg hC.le (Arc.Scale.pos hn p).le) (h.contact hj.le hy).field_meas x z

end Room
end Gauge
end Critical.Shield.Method.Vary

