import PaperAlignment.EarlierRateLayers
import PaperAlignment.EarlierJointBoard

/-! One exceptional set for all intermediate gates on every block and both ends of a physical observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRatePhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}




def RateWindow (E : Set (ℕ → Ω)) (D G L α K F : ℝ) :=
  ∀ (x : UnitTorus) {U : ℝ}, D*Real.exp y ≤ U →
    ∀ᵐ p ∂twins W (testing U x),
    p.1 ∉ E → p.2 ∉ E →
    p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ j, ∀ hj : j < s.grid.firstFace y, ∀ u : UnitTorus, dist u x ≤ U/2 →
      let ξ := max 0 (historyExponent m+22)
      d.room.self_of_nhds.SensorPair (hj.trans_le e.bound) p.1 p.2 u K A F
        (Real.exp (-ξ*A)) G L (earlierRateScale α ξ A (U/4/Real.exp y))

theorem SensorSetup.earlier_rate_physical {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∃ D G L α : ℝ, 1 ≤ D ∧ 1 ≤ G ∧ 1 ≤ L ∧ 0 < α ∧
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A θ C M : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∃ (E : Set (ℕ → Ω)) (F : ℝ), MeasurableSet E ∧
        (ν₀).real E ≤ 3 * Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
        ∀ {k : ℕ}, k < Tangent.Radii.count N A θ → ∀ {y : ℝ},
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∀ e : s.Shot y, d.RateWindow e E D G L α K F := by
  obtain ⟨D,G,L,α,hD,hG,hL,hα,hr⟩ := earlier_rate_layers W φ m B family K
  let D₀ := max (4*D) (8*(φ.radius+m.d.φ.radius))
  refine ⟨D₀,G,L,α,(show 1 ≤ 4*D by linarith only [hD]).trans (le_max_left _ _),hG,hL,hα,?_⟩
  obtain ⟨hc,_⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK g.localized
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hfixed] with R hf
  filter_upwards [ht.eventually hf] with J hf
  obtain ⟨n,γ,c,C,hγ,hc,hC,hf⟩ := hf
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hr.and hf)
  filter_upwards [eventually_ge_atTop N₀] with N hn
  intro A θ C' M x s d h hx hrun
  obtain ⟨hr,hf⟩ := hN₀ A (hn.trans d.fit.low)
  let t := Tangent.Radii.count N A θ
  let a := s.scheduled d.fit d.small (le_refl t)
  let h₀' := d.room.self_of_nhds
  have ht' : s.grid.logPoint (level s N θ t) < -β*A :=
    a.arc.1.trans_lt ((d.radius_upper (le_refl t)).trans_lt
      (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]))
  obtain ⟨E,hE,hp,hgood⟩ := hf h₀' a.bound ht' hx hrun
  refine ⟨E,Real.exp (saving γ n*A),hE,hp,?_⟩
  intro k hk y hl hu e b U hU
  have he := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hkt := (d.shot_between hk hl hu).2.2.trans (d.level_le (le_refl t) hk h)
  have hw := (d.earlier_board_strength hx).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le h (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have h₂ : D*Real.exp y ≤ U/4 := by
    linarith only [mul_le_mul_of_nonneg_right (show 4*D ≤ D₀ from le_max_left _ _) (Real.exp_pos y).le,hU]
  have h₃ : 3*(U/4) + m.padding φ h₀'.data.i s.grid (s.grid.firstFace y) ≤ U := by
    unfold h₀'
    linarith only [h₁,hU,mul_le_mul_of_nonneg_right
      (show 8*(φ.radius+m.d.φ.radius) ≤ D₀ from le_max_right _ _) (Real.exp_pos y).le]
  have hbase := hr h₀' he (neg_neg A).ge (x:=b) (Real.exp_pos y)
    ((Real.sqrt_le_sqrt ht₀).trans_eq heq) h₂ h₃
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [hbase] with p hp h₁' h₂' hz hz' j hj v hv
  exact hp a.bound hkt hξ (hgood p.1 h₁') (hgood p.2 h₂') hz hz' j hj v (by linarith only [hv])

#print axioms SensorSetup.earlier_rate_physical
end Board
end Gauge
end Critical.Shield.Method.Vary