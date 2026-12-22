import Critical.TransitArcCellPairing
import Critical.TransitArcCellCombination

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellCompleteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0


def fullPrice (B J C : ℝ) :=
  fourPrice (pairAmount B J) (packagePrice (pairAmount B J) C)

theorem fullPrice_pos (hb : 0 ≤ B) (hc : 0 ≤ C) (J : ℝ) : 0 ≤ fullPrice B J C := by
  have hh : 0 ≤ pairAmount B J := (by positivity : 0 ≤ B+3).trans (le_max_left _ _)
  have he := packagePrice_pos hh hc
  simp only [fullPrice,fourPrice]
  positivity

theorem FirstCellStep.patch {v : Gauge W φ m B M}
    (hh : FirstCellStep M N J (b u) (b r) (σ⁻¹*(u-r)⁻¹))
    (h₁ : v.Room (-M,b u,0)) (h₀ : v.Room (-M,b r,0))
    (hn : 1 ≤ N) (hu : M ≤ 2*N) (hd : σ⁻¹*(u-r)⁻¹ ≠ 0) (hJ : 0 ≤ J)
    (hk : ‖kinetic (b u)‖ ≤ β/1024) (hk' : ‖kinetic (b r)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/1024) (hl : ‖L‖ ≤ 1)
    (hG : ∀ i j, |σ⁻¹*(u-r)⁻¹| * |G (b u) i j-G (b r) i j| ≤ 2)
    (hs : Meter.ShortRate Z₀ (Real.exp (-M)) (v.grid.t 0) C κ) :
    FirstPatch P₀ (v.firstSecant a L b σ r u) M (fullPrice B J C) (patchWidth φ) (κ/2) := by
  let d := σ⁻¹*(u-r)⁻¹
  have ha₀ : ‖a‖ ≤ 1/32 := ha.trans (by linarith only [q.short])
  have ha₁ : ‖a‖ ≤ 1/8 := ha₀.trans (by norm_num)
  have hv := h₁.first_patch.enlarge (A:=pairAmount B J) (le_max_left _ _)
  have hw := h₀.first_patch.enlarge (A:=pairAmount B J) (le_max_left _ _)
  have hc := hh.tape h₁ h₀ hn hu hd hJ
  have hg (i j) : |d| * |h₁.data.G i j-h₀.data.G i j| ≤ 2 := by
    rw [h₁.point_eq.2.2,h₀.point_eq.2.2]
    exact hG i j
  have hx := h₁.first_short hk
  have hy := h₀.first_short hk'
  have hb := package_base hx hs ha₁ hv
  have hb' := package_base hy hs ha₁ hw
  have hz := package_delta hy hx hs ha₁ hv hw hd hc hg
  have hj := package_jet hy hs ha₀ hl hw
  refine ⟨h₀.firstDeck,fullPrice_pos (v.start 0).hb.le hs.cost J,
    h₀.firstDeck_split (le_max_right _ _),local_four hs.positive (le_max_left _ _)
      h₀.firstDeck_meas hv hw (hv.change hw hc) hb hb' hz hj ?_⟩
  intro f g z
  have he := h₁.firstDeck_entry a z
  rw [h₁.firstDeck_same h₀] at he
  rw [← h₀.firstDeck_jet hk' ha L f g z]
  simp only [localEntry,firstSecant,he,h₀.firstDeck_entry,cellDiff,
    ContinuousLinearMap.sub_apply,inner_sub_right]

end Gauge
end Critical.Shield.Method.Vary
