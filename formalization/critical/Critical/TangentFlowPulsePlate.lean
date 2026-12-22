import Critical.TangentFlowPulseFatou
import Critical.OriginFieldRamp
import Critical.TransitHeatPassage

/-! The preceding faces of any admissible observation have the required
cap. Passing to the limit avoids aligning two meshes of different initial times. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulsePlateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
private theorem from_through {g : Gauge W φ m B (-w.1)}
    (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hs : Trajectory.Body.Safe β (2*J) (-w.1) w.2.1)
    (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j) (ht : y < -β*(-w.1))
    (hr : 5*(2*R) < rates.height φ β (2*J))
    (hv : Through (s.rolling (-w.1) w.2.1) P y (2*R))
    (hc : ∀ a : Course (Space Ω) m, a.i.length = -w.1 →
      AdmissibleRecord W φ q m 2 B (2*J) a → ∀ j ≤ a.r.k,
      withinCap a P (rates.height φ β (2*J)*a.i.variance) j → priorSafe a P j) :
    PointCut.BeforeRecord W φ m B (2*J) rates (g.sample w.2.1) j := by
  let a := g.sample w.2.1
  obtain ⟨hb,hy',_⟩ := h.pulse_arc g hl hf hj hy ht
  have hp : Through a P y (2*R) := (s.through g w.2.1 hl hf ht).mp hv
  have he : withinCap a P (rates.height φ β (2*J)*a.i.variance) j := by
    intro i hi t hti
    have hu : t ≤ y := hti.2.trans ((a.r.logPoint_mono hi).trans hy'.1)
    exact (hp i (hi.trans hb).le t hti hu).trans_lt
      (mul_lt_mul_of_pos_right hr a.i.variance_pos)
  exact ⟨g.valid hs,hc _ (g.at_length _) (g.valid hs) _ hb.le he,he⟩

private theorem start_early (g : Gauge W φ m B M) {x : State} (hl : A ≤ M)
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

def PlateEntries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C N : ℝ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}, N ≤ A →
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) → w ∈ Plate β J A →
    Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    -A ≤ y → y ≤ -A/100 → ∀ l : ℕ, 0 < l → ∀ p : UnitTorus × UnitTorus,
      Bound (Seed.product P : Measure (ℕ → Ω)) l (fun u =>
        physicalHeatSmoothedKernel (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity)
        ((hw.self_of_nhds.contact hj.le hy).field u) p)
        (Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price (-w.1) l/(Real.exp y)^6))

theorem plate_entries (hc : PeelControl W φ q m 2 B (2*J) rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles)
    (hu : β ≤ 1/100000000) (hJ : 0 < J) (hR : 0 < R)
    (hr : 5*(2*(2*R)) < rates.height φ β (2*J))
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hh : ∀ᶠ M in atTop, ∀ a : Course (Space Ω) m, a.i.length = M →
      AdmissibleRecord W φ q m 2 B (2*J) a → ∀ j ≤ a.r.k,
      withinCap a P (rates.height φ β (2*J)*a.i.variance) j → priorSafe a P j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, PlateEntries W φ m B J R C N := by
  obtain ⟨C,hC,hc'⟩ := prefix_cold hc hz hmv hm
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp
    (hg.and (hh.and (hc'.and (Gauge.account W φ m B))))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop M₀,eventually_gt_atTop (64*(2*J)),
    eventually_ge_atTop (1:ℝ)] with N hN hJ' hn
  intro A s w hL hw hp hv j hj y hy hl ht l hℓ p
  have ha := (h₀ A (hN.trans hL)).2.2.2 s
  refine boundary_slot (l:=l) hw.self_of_nhds ha hj.le hy p (show 0 < radiusTime y/32 by have := Alarm.Mass.pos y; positivity) (fun u =>
    Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price (-u.1) l/(Real.exp y)^6)) ?_ ?_
  · have hpos := hw.self_of_nhds.pos
    unfold Arc.Scale.price Source.scalar
    fun_prop (disch := positivity)
  refine (dense_modes hw hJ (hJ'.trans_le hL) (by positivity) hp hv).mono ?_
  rintro u ⟨d,hA,hf,hs,hh'⟩
  obtain ⟨⟨g⟩,hpre,hE,_⟩ := h₀ _ (hN.trans (hL.trans hA))
  have hi : y < -β*(-u.1) := by
    have hb := Nat.lt_floor_add_one (-u.1)
    rw [hf] at hb
    have hc : -u.1 ≤ A+1 := hb.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [ht,mul_le_mul_of_nonneg_left hc q.beta.le,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,hn,hL]
  have hp' : Through (s.rolling (-u.1) u.2.1) P y (2*(2*R)) :=
    fun i hi' z hz ht' => hh' i hi' z hz (ht'.trans ht)
  have he := from_through (s:=s) (j:=j) (y:=y) (R:=2*R) (J:=J) (h:=d) (g:=g) hA hf hs hj hy hi hr hp' hpre
  exact ⟨d,hE d g rfl hA hf hj he hy hi (start_early g (x:=u.2.1) hA hl) l hℓ p.1 p.2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
