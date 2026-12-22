import PaperAlignment.ShapeSolveNarrow
import PaperAlignment.ShapeSolveAccount
import Critical.TangentFlowPulsePlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulseCold : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ}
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

private theorem segment_shorter_shift {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → Op} {p : ℕ} {σ σ' : ℝ} {hs : 0 < σ} {ht : 0 < σ'}
    {r E : ℝ} (he : σ = σ')
    (h : Arc.Entries μ p hs r V E) :
    Arc.Entries μ p ht r V E := by
  subst σ'
  exact h

private theorem segment_shorter_entry {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → Op} {p : ℕ} {t M' : ℝ} (ht : PointCut.HalfSpan t y)
    (ht' : radiusTime t = radiusTime y/2) (ha : M' = M)
    (hn : 1 ≤ M) (hC : 0 < C)
    (hread : Arc.Entries μ p (Force.peeling t) (Real.exp t) V (C*Arc.Scale.price M' p)) :
    Arc.Entries μ p (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity)
      (Real.exp y) V (64*C*Arc.Scale.price M p) := by
  subst M'
  have hn' := mul_nonneg hC.le (Arc.Scale.pos hn p).le
  have hz' : radiusTime t/16 = radiusTime y/32 := by rw [ht']; ring
  obtain ⟨h₁,h₂⟩ := ht.pair
  refine segment_shorter_shift hz' (hs:=Force.peeling t) ?_
  intro x z
  refine (hread x z).mono (mul_nonneg (Arc.weight_pos (Real.exp_pos _) x z).le (by positivity)) ?_
  refine mul_le_mul (Arc.weight_mono (Real.exp_pos _) h₁ x z) ?_ (by positivity)
    (Arc.weight_pos (Real.exp_pos _) x z).le
  exact (div_le_div_of_nonneg_left hn' (by positivity)
    (pow_le_pow_left₀ (by positivity) (show Real.exp y/2 ≤ Real.exp t by
      linarith only [h₂]) 6)).trans_eq (by ring)

theorem segment_entries_cold (hc : SegmentPeelControl W φ ψ q m 2 B J κ rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = M → ∀ {j : ℕ}, j < a.r.k →
      PointCut.SegmentBefore W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J κ a j →
      ∀ {y : ℝ}, y ∈ a.r.arc j → a.r.logPoint 0 ≤ y-Real.log 2/2 →
      ∀ p : ℕ, 0 < p → Arc.Entries (supply P) p
        (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity)
        (Real.exp y) (courseField a j y) (C*Arc.Scale.price M p) := by
  obtain ⟨C,hC,hh⟩ := PointCut.segment_narrow_entries hc hz hmv hm
  refine ⟨64*C,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with M hM hn
  intro tₛ htₛ a ha j hj ho y hy hstart p hp
  let t := y-Real.log 2/2
  have hs : radiusTime t = radiusTime y/2 := peel_half y
  have htime : radiusTime y = 2*radiusTime t := by rw [hs]; ring
  have hv : PointCut.HalfSpan t y :=
    ⟨sub_le_self _ (half_pos (Real.log_pos (by norm_num))).le,htime.le⟩
  have ht' := hM (a:=a) htₛ ha hj ho hy hv hstart htime p hp
  exact segment_shorter_entry hv hs ha hn hC ht'

theorem segment_prefix_cold (hc : SegmentPeelControl W φ ψ q m 2 B J κ rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {A : ℝ} {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      (g : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B (-w.1)), -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    ∀ {j : ℕ} (hj : j < s.grid.k), PointCut.SegmentBefore W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J κ (g.sample w.2.1) j →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc j), y < -β*(-w.1) →
      (g.sample w.2.1).r.logPoint 0 ≤ y-Real.log 2/2 →
      ∀ p : ℕ, 0 < p → ∀ x z, Bound ν₀ p (fun u =>
        physicalHeatSmoothedKernel (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity) ((h.contact hj.le hy).field u) (x,z))
        (Arc.weight (Real.exp y) x z*(C*Arc.Scale.price M p/(Real.exp y)^6)) := by
  obtain ⟨C,hC,hh⟩ := segment_entries_cold hc hz hmv hm
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with M hM hn
  intro tₛ htₛ A s w h g he hl hf j hj ho y hy ht hstart p hp x z
  obtain ⟨hk,hy',_⟩ := h.pulse_arc g hl hf hj hy ht
  have ht' := hM htₛ ((g.at_length w.2.1).trans he) hk ho hy' hstart p hp
  exact pulse_bound (h.pulse_entries g hl hf hj hy ht ht') hp (Real.exp_pos _)
    (mul_nonneg hC.le (Arc.Scale.pos hn p).le) (h.contact hj.le hy).field_meas x z

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart (segment)
local instance solvePulsePlate : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {κ : ℝ}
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




open Scan

include h in
private theorem segment_from_through {g : Gauge W φ m B (-w.1)}
    (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hs : Trajectory.Body.Safe β (2*J) (-w.1) w.2.1)
    (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j) (ht : y < -β*(-w.1))
    (hr : 5*(2*R) < κ)
    (hv : Through (s.rolling (-w.1) w.2.1) P y (2*R))
    (hc : ∀ a : Course (Space Ω) m, a.i.length = -w.1 →
      AdmissibleRecord W φ q m 2 B (2*J) a → ∀ j ≤ a.r.k,
      withinCap a P (κ*a.i.variance) j → priorSafe a P j) :
    PointCut.SegmentBefore W φ m B (2*J) κ (g.sample w.2.1) j := by
  let a := g.sample w.2.1
  obtain ⟨hb,hy',_⟩ := h.pulse_arc g hl hf hj hy ht
  have hp : Through a P y (2*R) := (s.through g w.2.1 hl hf ht).mp hv
  have he : withinCap a P (κ*a.i.variance) j := by
    intro i hi t hti
    have hu : t ≤ y := hti.2.trans ((a.r.logPoint_mono hi).trans hy'.1)
    exact (hp i (hi.trans hb).le t hti hu).trans_lt
      (mul_lt_mul_of_pos_right hr a.i.variance_pos)
  exact ⟨g.valid hs,hc _ (g.at_length _) (g.valid hs) _ hb.le he,he⟩

private theorem segment_start_early (g : Gauge W φ m B M) {x : State} (hl : A ≤ M)
    (hy : -A ≤ y) :
    (g.sample x).r.logPoint 0 ≤ y-Real.log 2/2 := by
  have hb : Real.log (Real.sqrt (g.grid.t 0)) ≤ Real.log (Real.exp (-M)/2) :=
    Real.log_le_log (Real.sqrt_pos.mpr (g.grid.pos 0)) g.initial_radius
  have h₀ : (g.sample x).r.logPoint 0 ≤ Real.log (Real.exp (-M)/2) := by
    rw [Mesh.logPoint,Nat.zero_min]
    exact hb
  refine h₀.trans ?_
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  exact sub_le_sub ((neg_le_neg hl).trans hy)
    (half_le_self (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))

theorem segment_plate_entries (hc : SegmentPeelControl W φ ψ q m 2 B (2*J) κ rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles)
    (hu : β ≤ 1/100000000) (hJ : 0 < J) (hR : 0 < R)
    (hr : 5*(2*(2*R)) < κ)
    (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hh : ∀ᶠ M in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ a : Course (Space Ω) m, a.i.length = M →
      AdmissibleRecord W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m 2 B (2*J) a → ∀ j ≤ a.r.k,
      withinCap a P (κ*a.i.variance) j → priorSafe a P j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), PlateEntries W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J R C N := by
  obtain ⟨C,hC,hc'⟩ := segment_prefix_cold hc hz hmv hm
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp
    (hg.and (hh.and (hc'.and (ShapeGauges.shape_account W φ ψ m B))))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop M₀,eventually_gt_atTop (64*(2*J)),
    eventually_ge_atTop (1:ℝ)] with N hN hJ' hn
  intro tₛ htₛ A s w hL hw hp hv j hj y hy hl ht l hℓ p
  have ha := (h₀ A (hN.trans hL)).2.2.2 ⟨tₛ,htₛ⟩ s
  refine boundary_slot (l:=l) hw.self_of_nhds ha hj.le hy p (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity) (fun u =>
    Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price (-u.1) l/(Real.exp y)^6)) ?_ ?_
  · have hpos := hw.self_of_nhds.pos
    unfold Arc.Scale.price Source.scalar
    fun_prop (disch := positivity)
  refine (dense_modes hw hJ (hJ'.trans_le hL) (by positivity) hp hv).mono ?_
  rintro u ⟨d,hA,hf,hs,hh'⟩
  obtain ⟨⟨F⟩,hpre,hE,_⟩ := h₀ _ (hN.trans (hL.trans hA))
  let g := F.chart tₛ htₛ
  have hi : y < -β*(-u.1) := by
    have hb := Nat.lt_floor_add_one (-u.1)
    rw [hf] at hb
    have hc : -u.1 ≤ A+1 := hb.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [ht,mul_le_mul_of_nonneg_left hc q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,hn,hL]
  have hp' : Through (s.rolling (-u.1) u.2.1) P y (2*(2*R)) :=
    fun i hi' z hz ht' => hh' i hi' z hz (ht'.trans ht)
  have he := segment_from_through (s:=s) (j:=j) (y:=y) (R:=2*R) (J:=J) (h:=d) (g:=g) hA hf hs hj hy hi hr hp' (hpre htₛ)
  exact ⟨d,hE htₛ d g rfl hA hf hj he hy hi (segment_start_early g (x:=u.2.1) hA hl) l hℓ p.1 p.2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end
