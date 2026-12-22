import Critical.TangentDuoPanelWalk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelOpenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelOpenSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelOpenBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

theorem panel_opening (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), m.Localized ρ 1 K)
    (o : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {D₀ : ℝ} {s : Gauge W φ m B A} {w : Input}
    {h : s.Room w} (b : FlatBoard h θ D₀), A ≤ -w.1 → |D₀| ≤ A →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    (∀ i < b.grid.part.count, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
    ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : Column} {H : ℝ}, 0 ≤ H →
      ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (7*A)*H →
      shortSize s (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) ≤ A^9*H →
      ∀ {j l : ℕ}, j < b.grid.part.count → l ∈ b.faces j → s.grid.t (l+1) ≤ A^o*s.grid.t 0 →
      Even.Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))) 256
        (fun z => Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X •
          (b.terminalMotion (j+1) X).response l z) (Real.exp (A/25600)*H/s.startTime) := by
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let p := 204800*n+256
  have hn : 0 < p := by unfold p; omega
  have hn' : 256 ≤ 2*p := by unfold p; omega
  let a₀ := o*r+5+9
  let b₀ := o*t+1
  filter_upwards [terminal_probes (W:=W) (φ:=φ) (B:=B) m hp,Room.width_moment (Nat.mul_pos (by decide : 0 < 2) hn) W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),
    (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop 1), eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    eventually_ge_atTop (2+Even.pairCost p*2), Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (4*basisCharge)), finite_budget a₀ (b₀+38+o) n hn
      (by unfold p; omega)]
      with A hm hw hpu hR hφ hψ hθ' h₂ h₃ h₄ h₅ h₆ h₇

  intro D₀ s w h b hP h₁ hs hc hgu X H hh hv hX j l hj hl hV
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^9*H) := by
    refine (mul_le_mul h₆ hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  have hT := b.panel_begin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := b.panel_earlier hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : s.grid.firstFace (b.grid.atTime i) ≤ s.grid.firstFace (-β*A) := by
    have hz := b.terminal_levels (hi.trans hj.le)
    change s.grid.firstFace (b.grid.atTime i) ≤
      s.grid.firstFace (b.grid.atTime b.grid.part.count) at hz
    rwa [b.grid.last] at hz
  have he' := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (j+1)).bound
  have hq := b.panel_walk (j:=j) hP hφ hψ hθ' (fun i hi => hc _ (hi.trans_le hj))
    (fun u hu => hpu h hP hu _) (fun i hi => hs _ (he i hi)) hgu (hm s)
    ((by decide : 128 ≤ 256).trans hn') (hw h b.room hL) hX hY
    (fun i hi => hr (hf i hi).1 (hf i hi).2.1) (fun i hi => (hf i hi).2.2)
    (fun i hi => ht (hf i hi).1 (hf i hi).2.1 hR)
    le_rfl he'.le (ht he' hV hR)
  have hu := transfer_growth s (row_growth s b.grid.fit.positive.le le_rfl h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz := h₇ (Nat.succ_le_succ hT)
    (le_add_of_nonneg_right (transferPrice_nn s D₀ A p o b₀)) hu
  obtain ⟨Y,hY',hY''⟩ := hq
  refine (Even.Capped.mono_measure (μ:=ν₀) (p:=256)
    (f:=b.terminalValue (j+1) X (b.terminalWalk X (j+1)) l) ⟨Y,hY'.limit hn',hY''⟩
      Measure.restrict_le_self).mono ?_
  apply div_le_div_of_nonneg_right _ s.startTime_pos.le
  unfold a₀ at hz
  rw [pow_add _ (o*r+5)] at hz
  simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

