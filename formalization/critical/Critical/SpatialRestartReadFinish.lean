import Critical.SpatialRestartReadRange
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartReadFinishFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance restartReadFinishSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartReadFinishBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

theorem read_finish (hd : DecisionJets W φ m B) (hd' : d.DecisionSignals)
    (h : Regime C N θ) (hb : 0 < B) (hj : j < endIndex)
    (X : TangentV) (hw : w ∈ Plate β J A)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N) (hr : 15*(M*Real.log N) ≤ A^3)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (hp : SharedPrefix W (indices j) (testing (size) x) μ) :
    ∀ᵐ z ∂μ,
      z.1 ∈ (h₀).safe (indices j) → z.2 ∈ (h₀).safe (indices j) →
      Rest (h₀) (nearFace s N θ j) (indices j) x (A^3*rad j) z.1 →
      Rest (h₀) (nearFace s N θ j) (indices j) x (A^3*rad j) z.2 →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing ((size)/5) x) →
        s.potentialAt (indices j) w z.1 (u:H₀) = s.potentialAt (indices j) w z.2 (u:H₀) ∧
        d.supplied X hj.le (indices j) z.1 (u:H₀) =
          d.supplied X hj.le (indices j) z.2 (u:H₀) := by
  have hl := d.level_open hj.le
  have hh : 1 ≤ 15*(M*Real.log N) := by
    linarith only [hM, φ.radius_nonneg, m.d.φ.radius_nonneg]
  have hv := d.fit.pos hj.le
  have hpos : 0 < size := mul_pos (zero_lt_one.trans_le hh) hv
  obtain ⟨i,hi,hu,ht⟩ := d.saved_cut h hb hj.le hh hr
  have hf := d.nearFace_first hj le_rfl hl hi.le ht
  have hsmall : (size)/5 ≤ A^3*rad j := (div_le_self hpos.le (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hr hv.le)
  have he := hi.trans hl
  have hc : 0 < (size)/5 + m.cost s.grid (⌊A⌋₊:ℝ) i ∧
      2*((size)/5 + m.cost s.grid (⌊A⌋₊:ℝ) i) + 2*m.padding φ (h₀).data.i s.grid i ≤ size := by
    rcases hu with rfl|hu
    · simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
      have hp₁ := d.tiny_padding hw hl hi.le (S:=(rad j)^2)
        (by rw [Real.sqrt_sq hv.le]; exact d.fit.site_le h (Nat.zero_le _) hj.le)
        ((Real.sqrt_le_iff.mp (d.saved_between hj.le).1).2)
      rw [Real.sqrt_sq hv.le] at hp₁
      refine ⟨by positivity,?_⟩
      linarith only [hp₁,mul_le_mul_of_nonneg_right hM hv.le,
        mul_le_mul_of_nonneg_right hh hv.le,hv]
    obtain ⟨h₁,_,h₂⟩ := d.long_interior hw he hB hφ hm ha hu
    exact ⟨h₁,h₂⟩
  let v := forward (r₀) w.2.1.2.1 X
  have htw := d.read_twin hd h hj X hw he hi hM x v hp hc.1 hc.2
  have hq := d.near_quiet hd hd' hi.le hl.le hj.le X x ((size)/5)
  have hsafe : (h₀).safe (indices j) ⊆ (h₀).safe i := Shot.later_safe (h₀) hi.le
  filter_upwards [htw,hp.left.quasiMeasurePreserving.ae hq,
    hp.right.quasiMeasurePreserving.ae hq] with z hz h₁ h₂
  intro hv₁ hv₂ hr₁ hr₂ u hu
  obtain ⟨he₁,he₂⟩ := h₁ hv₁ (hr₁.inside hf hsmall) u hu
  obtain ⟨he₃,he₄⟩ := h₂ hv₂ (hr₂.inside hf hsmall) u hu
  obtain ⟨hp',hq'⟩ := hz.2 (hsafe hv₁) (hsafe hv₂) (u:H₀) hu
  refine ⟨he₁.trans ((hz.1 (u:H₀) hu).trans he₃.symm),he₂.trans (Eq.trans ?_ he₄.symm)⟩
  simp only [supplied,correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,hq']
  rw [hp']

omit [Nonempty Ω] in
instance saved_probability (hj : j < endIndex) (t : UnitTorus)
    (i : Local.Lattice.Site (Tangent.Radii.order N A θ j)) :
    IsProbabilityMeasure (d.savedLaw hj t i) := Twin.lawProbability _ _

theorem saved_finish (hd : DecisionJets W φ m B) (hd' : d.DecisionSignals)
    (h : Regime C N θ) (hb : 0 < B) (hj : j < endIndex)
    (X : TangentV) (hw : w ∈ Plate β J A)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ M*Real.log N) (hr : 15*(M*Real.log N) ≤ A^3)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (t : UnitTorus) (a : Local.Lattice.Site (Tangent.Radii.order N A θ j)) :
    let x := t + Local.Lattice.center a
    ∀ᵐ z ∂d.savedLaw hj t a,
      z.1 ∈ (h₀).safe (indices j) → z.2 ∈ (h₀).safe (indices j) →
      Rest (h₀) (nearFace s N θ j) (indices j) x (A^3*rad j) z.1 →
      Rest (h₀) (nearFace s N θ j) (indices j) x (A^3*rad j) z.2 →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing ((size)/5) x) →
        s.potentialAt (indices j) w z.1 (u:H₀) = s.potentialAt (indices j) w z.2 (u:H₀) ∧
        d.supplied X hj.le (indices j) z.1 (u:H₀) =
          d.supplied X hj.le (indices j) z.2 (u:H₀) := by
  exact d.read_finish hd hd' h hb hj X hw hM hr hB hφ hm ha _ (d.saved_prefix hj t a)

end Board
end Gauge
end Critical.Shield.Method.Vary
