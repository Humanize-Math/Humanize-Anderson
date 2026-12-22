import PaperAlignment.EarlierFocusedIdle

/-! No extra moment or normalization premise, including singleton and zero velocity cases. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedAllCostsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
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

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


theorem earlier_focus_all_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m)
    (hh : 103 < m.H) (B M θ Z : ℝ) (n : ℕ) (a g : EarlierDrift)
    (hZ : 30 ≤ Z) (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    let f := largePower θ (chosenPower Z) (2*n)
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (_e : s.Shot y) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
      ∀ (x b : UnitTorus) {U E : ℝ}, Real.exp y ≤ U → Real.exp (-A) ≤ E →
        Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
        d.FocusUniform y hk X Z n x b U δ₀ δ (Room.focusedExponent m) E a g
          (focusedPolynomial a g A n f * d.paperMajor X H k) := by
  intro f
  obtain ⟨g₀,h₁⟩ := true_table W φ m B M 2 θ Z n hZ
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [h₁,earlier_focus_polynomial W φ m family hh B M 2 θ Z n a g le_rfl hZ hδ hδ₀,
    reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N h₁ h₂ h₃ h₄ h₅
  intro A C y J x₀ s d k hk hr hx hl hu hs X e H hX x b U E hU he hE
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  by_cases hne : forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X = 0
  · have hε : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
      let r := d.room.self_of_nhds
      have hu' : r.data.i.ε = Real.exp (-(-(-A))) := record_scale r.pos x₀
      rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith only [d.fit.low,h₅,hw,Real.add_one_le_exp (- -A)]
    have hH := (norm_nonneg _).trans hX
    have hp := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
    refine earlier_focus_idle e hr (fun i hi =>
      hT A (h₄.trans d.fit.low) d.room.self_of_nhds d.room hε (d.motion hi X)) hne ?_
    have ha₁ := radialCost_nn a.hκ
    have ha₂ := radialCost_nn g.hκ
    have ha₃ := radialCost_nn (half_pos g.hκ)
    have := s.pos
    unfold focusedPolynomial focusHeight focusVariation
    positivity
  have hres : d.ThermalReserve 256 := h₃ d hw hv
  obtain ⟨_,⟨t⟩⟩ := h₁ d hk hr hres hl hu hs X
  exact h₂ d hk hr (d.earlier_board_strength hx).1 (neg_neg A) hx hl hu hs X e t hne hX x b hU he hE

#print axioms earlier_focus_all_costs

end Board
end Gauge
end Critical.Shield.Method.Vary