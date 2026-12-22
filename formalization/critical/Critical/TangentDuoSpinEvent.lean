import Critical.TangentDuoPlateFinal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinEventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

open Board

local notation "last" => s.grid.firstFace (-β*A)

/-- A terminal observation only depends on the safe set through its own face. -/
def at_finish (h : s.Room w) (p : FlatGrid A β θ)
    (hr : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A D₀))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {E : Set (ℕ → Ω)} (he : MeasurableSet E) :
    FlatBoard h θ D₀ where
  grid := p
  ready := hr
  room := hw
  good := h.safe (last) ∩ E
  measured := by
    have hu := (s.flat_shot p p.part.count).bound
    rw [p.last] at hu
    exact (h.safe_meas hu).inter he
  safe i z hz := by
    have hu := (s.flat_shot p p.part.count).arc
    rw [p.last] at hu
    exact Shot.later_safe h (s.grid.first_le ((p.interval i).2.trans hu.2)) hz.1

def MeasuredEnd (p : FlatBoard h θ D₀) : Prop :=
  ∃ E, p.good = h.safe (last) ∩ E ∧
    (ν₀).real Eᶜ ≤ Real.exp (-256*((historyExponent m+63)*A))

theorem at_finish_measured (h : s.Room w) (p : FlatGrid A β θ)
    (hr : Prepared p.cells (annulus A θ) A (Tangent.Radii.window A D₀))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {E : Set (ℕ → Ω)} (he : MeasurableSet E)
    (hm : (ν₀).real Eᶜ ≤ Real.exp (-256*((historyExponent m+63)*A))) :
    (at_finish h p hr hw he).MeasuredEnd :=
  ⟨E,rfl,hm⟩

theorem MeasuredEnd.excluded {p : FlatBoard h θ D₀} (hp : p.MeasuredEnd) (hA : 1 ≤ A)
    (hs : (ν₀).real (h.safe (last))ᶜ ≤ Real.exp (-(restartPrice m K + 2)*A)) :
    (ν₀).real p.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) := by
  obtain ⟨E,hE,hμ⟩ := hp
  have hc : 256*(historyExponent m+63) ≤ restartPrice m K+2 := by
    unfold restartPrice
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  have hb : (ν₀).real (h.safe (last))ᶜ ≤ Real.exp (-256*((historyExponent m+63)*A)) :=
    hs.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hc s.pos.le]))
  rw [hE,compl_inter]
  refine (measureReal_union_le _ _).trans ((add_le_add hb hμ).trans ?_)
  rw [←two_mul]
  have he : 2 ≤ Real.exp (256*A) :=
    le_trans (by linarith only [hA]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem measured_exclusion
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (p : FlatBoard h θ D₀),
      p.MeasuredEnd → (-A,x,0) ∈ Plate β J A → Through (s.sample x) P (-β*A) (2*R) →
      (ν₀).real p.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (terminal_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT
    hcover.1 hcover.2)] with R hs
  filter_upwards [ht.eventually hs] with J hs
  filter_upwards [hs,eventually_ge_atTop (1:ℝ)] with A hs hA s x h θ D₀ p hp hP hrun
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  exact hp.excluded hA (hs h hx hrun _ le_rfl)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
