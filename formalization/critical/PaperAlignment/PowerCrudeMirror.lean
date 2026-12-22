import PaperAlignment.PowerCrudeMuted
import PaperAlignment.PowerCrudeJet
import PaperAlignment.CrudeMirror
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcMirrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance pcMirrorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance pcMirrorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)

theorem near_twin_global (h : Regime C N θ)
    (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A)
    (hi : i < s.grid.k) {S F : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (x : UnitTorus) (v : Input)
    (hR : 0 < R/5+(cost₀))
    (hP : 2*(R/5+(cost₀))+2*m.padding φ (h₀).data.i s.grid i ≤ R) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (
        ∀ u : H₀, Inside u x (R/5) →
          (h₀).tangentJet i z.1 v u = (h₀).tangentJet i z.2 v u ∧
          (d.motion hk X).response i z.1 u = (d.motion hk X).response i z.2 u) := by
  have hp : 0 ≤ m.padding φ (h₀).data.i s.grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg (h₀).data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have he := (h₀).twin_match hi x hR (show _ ≤ R by linarith only [hP,hp])
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,(h₀).twin_tangent_global d.room v hi x hR hP,
    (h₀).match_rate (π₀) hi.le (testing R x),
    d.near_zone h hθ hk X hi hw ht hF hr x,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae ((h₀).hidden_all (π₀) hi.le x (R/5))]
    with z hz hj hv hm' hs
  refine ⟨fun u h => (h₀).match_potential hz h,?_⟩
  intro u hf
  refine ⟨hj u hf,?_⟩
  let V := (d.motion hk X).perturb
  have he' := hs (V.average volume z.1 - V.average volume z.2)
    (fun b hb y hy => hm' b hb y (hy.trans (by linarith only [hP,hp]))) u hf
  rw [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  exact he'.trans (hv hz _ u hf)

theorem mirror_global (h : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV)
    (hw : w ∈ Plate β J A) (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    {S : ℝ} (hs : (Real.exp t)^2 ≤ S) (ht' : rad k ≤ Real.sqrt S)
    (hr : Cubic.Warm.zone N (nearThreshold m φ M) θ S ≤ R)
    (hL : (20*m.dependency)*A*Real.exp t ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt l w z.1 u =
        s.potentialAt l w z.2 u) ∧
      (
        ∀ u : H₀, Inside u x (R/5) → d.driver hk X l z.1 u = d.driver hk X l z.2 u) := by
  have hc : s.grid.t l ≤ (Real.exp t)^2 := by
    have hu := (s.grid.onArc hl.le ht).before
    change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg] at hu
  obtain ⟨_,hr',hp⟩ := d.near_base hw hθ hl
    ((d.fit.site_le h (Nat.zero_le k) hk).trans ht') (hc.trans hs) le_rfl hr
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  let c := m.cost s.grid (⌊A⌋₊:ℝ) l
  have hc₀ : 0 ≤ c := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  have hb : c ≤ m.dependency*A*Real.exp t := by
    have := m.dependency_pos
    have := s.pos
    have := Real.exp_pos t
    unfold c
    cases l with
    | zero =>
      simp only [Method.cost,Finset.range_zero,Finset.sum_empty]
      positivity
    | succ l =>
      refine (m.cost_bound s.grid (zero_lt_one.trans_le hn) l (Nat.lt_of_succ_lt hl)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le s.pos.le) m.dependency_pos.le)
        ((Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (Real.exp_pos t).le))
        (Real.sqrt_nonneg _) (mul_pos m.dependency_pos s.pos).le
  have he := d.near_twin_global h hθ hk X hw hl ht' le_rfl hr x
    (forward (r₀) w.2.1.2.1 X) (by change 0 < R/5+c;positivity)
    (by change 2*(R/5+c)+_ ≤ R; linarith only [hp _ le_rfl,hb,hL])
  filter_upwards [he] with z hz
  refine ⟨hz.1,?_⟩
  intro u hu
  obtain ⟨hv,he'⟩ := hz.2 u hu
  simp only [driver,U,value,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  unfold motion at he'
  rw [hv,he']

end Board
end Gauge
end Critical.Shield.Method.Vary


end
