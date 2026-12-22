import PaperAlignment.ShapeChordSameness
import PaperAlignment.ShapeChordUnitMass
import PaperAlignment.ShapeChordWide
import Critical.OriginPointReal

/-! Initial mass pivot for each actual fixed shape and the whole
box of trial noise and matrix corrections. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordUnitEntryOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
open Gauge.Shot (allowance)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.Difference Tangent.Radii
variable {τ : ℝ} (f : Fit N A τ) (hu : β ≤ 1/100000000)
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "stage" => (F.pinned r₀)


variable (U : ℕ → Bloc → (ℕ → Ω) → Op)
local notation "T" => Match.ShapeSolve.Sensor.rows (shapeSensor hw f hu U)
local notation "kk₀" => F.grid.firstFace (Real.log (rad 0))

theorem first_estimate {J C R t : ℝ} (hp : w ∈ Plate β J A) (hs : w.2.1.2.1^2*N ≤ 64)
    (ha : hw.self_of_nhds.Activation (kk₀) (Real.exp (-β*A)))
    (hv : (ν₀).real (hw.self_of_nhds.safe (kk₀))ᶜ ≤ 1/100)
    (h₁ : FirstMass W (segment φ ψ r₀.val r₀.property) m B J N hu)
    (hf : ((stage).scheduled f hu (Nat.zero_le _)).ShapeFlight
      hw.self_of_nhds φ ψ C R (rad 0) t)
    (hd : ((stage).scheduled f hu (Nat.zero_le _)).ChordZone hw.self_of_nhds (rad 0))
    (hL : 4/β^2 * (allowance β A)^2 + 1/20 + 1/20 ≤ Real.exp A * (19/20))
    (b : ℝ) (H : MatrixData) (hb : |b| ≤ w.2.1.2.1) (hH : ‖H‖ ≤ 1) :
    (T).m 0 (0,1,0,0) ≠ 0 ∧ |(T).m 0 (1,0,b,H)| ≤ Real.exp A*|(T).m 0 (0,1,0,0)| := by
  let e' : Gauge.Bounds := ⟨0,0,0⟩
  let a := hw.self_of_nhds
  have hg : 0 < w.2.1.2.1 := (values a.pos w.2.1 a.inside).2.1 ▸ a.data.g_positive
  obtain ⟨hm,hn,hz⟩ := h₁ (stage) hw f hp hs ha hv e'
  refine scalar_entry (b:=b) (C:=4/β^2 * (allowance β A)^2) ((T).m 0) hg H ?_ ?_ ?_ ?_ (Real.exp_pos _).le ?_
  rotate_left 4
  · exact (add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (by norm_num)
      (by rw [abs_div,abs_of_pos hg,div_le_one hg]; exact hb)))
      (mul_le_of_le_one_right (by norm_num) hH)).trans hL
  · rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,1,0,0) rfl]
    exact hm
  · rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,0,w.2.1.2.1,0) rfl]
    exact hn
  · rw [same_mass hw f hu U e' 0 (Nat.zero_le _) (0,0,0,H) rfl]
    exact hz H
  · let r := (stage).scheduled f hu (Nat.zero_le _)
    have ht : (a.contact r.bound r.arc).S = (rad 0)^2 := by
      change Real.exp (-(-Real.log (rad 0)))^2 = _
      rw [neg_neg,Real.exp_log (f.pos (Nat.zero_le _))]
    have hh := unit_mass r a hw hf hd (ht.le.trans (cell_small hw f 0 (Nat.zero_le _)))
    change |(rad 0)^2*paired ((stage).scheduled f hu (min_le_right 0 (endIndex))) a hw (rad 0) (1,0,0,0) 0| ≤ _
    simp only [min_eq_left (Nat.zero_le _)]
    rw [←ht,paired_zero]
    exact hh

end ShapeGauges
end Critical.Shield.Method.Vary
end