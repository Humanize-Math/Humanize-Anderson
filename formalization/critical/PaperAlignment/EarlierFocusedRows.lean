import PaperAlignment.EarlierFocusedRisk
import PaperAlignment.EarlierFocusedRaw
import PaperAlignment.EarlierFocusedRate

/-! The point bound, separation, and conditional approximation for the row itself, on the full law. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory

variable {χ D₀ : ℝ}

def jumpSpaceAmount (d : Board s w N θ M) (X : TangentV) (k n f : ℕ)
    (g₀ : TrueRule q) (H κ η K₀ K₂ u Z : ℝ) :=
  let L := d.motionAmount X H κ η (↑(2*(f+2):ℕ)) K₀ u k
  let P₀ := earlierPanelAmount g₀ A n f u (d.paperMajor X H k) (H*Real.exp (-K₂*A))
  let E := earlierDecayFloor (earlierDecay q/10) A u
  P₀ + ‖jumpSpacePrice (earlierC q) u E‖ * Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*L + Real.exp (-2*A)*H

def jumpLocalAmount (d : Board s w N θ M) (X : TangentV) (k n f : ℕ)
    (g : EarlierDrift) (H κ η K₀ K₂ u U r Z D K χ γ : ℝ) :=
  let L := d.motionAmount X H κ η (↑(2*(f+2):ℕ)) K₀ u k
  let P₀ := driftAmount g A n f (U/2/r) (d.paperMajor X H k) (H*Real.exp (-K₂*A))
  let E := earlierDecayFloor (jumpDelta q n χ γ) A (U/r)
  P₀ + ‖focusJumpChange (earlierC q) D K*E‖ * Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L) + Real.exp (-2*A)*H

def JumpRows (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k n f : ℕ)
    (g₀ : TrueRule q) (g : EarlierDrift) (H κ η K₀ K₂ Z D K χ γ D₀ : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    (∀ u : ℝ, 0 ≤ u → u ≤ A^2 → u*Real.exp y ≤ dist p.1 p.2 →
      Bound ν₀ 128 V (d.jumpSpaceAmount X k n f g₀ H κ η K₀ K₂ u Z)) ∧
    ∀ u U : ℝ, 0 ≤ u → u*Real.exp y ≤ U → D₀*Real.exp y ≤ U → U ≤ A^2*Real.exp y →
      dist p.1 p.2 ≤ U/960 →
      (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z)
        (d.jumpLocalAmount X k n f g H κ η K₀ K₂ u U (Real.exp y) Z D K χ γ)

theorem jump_rows {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (t : d.TrueTable hk e X ν n g₀ K₂)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.NearWindow e k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad (candidate θ (chosenPower ν) k a))
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hrisk : (ν₀).real (d.jumpAllowed y D₁ D₂)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (hglobal : ∀ {l : ℕ} (hl : l ≤ endIndex) (p : PT), Bound ν₀ 256 (d.rowEntry hl X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H₁))
    (hD₀ : 0 ≤ D₀) (hD₀' : D₀ ≤ A^2) (hχ : 0 < χ) (hγ : 0 < γ) (hD'' : 0 ≤ D)
    (hj : ∀ (p : PT) (b : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U → U ≤ A^2*Real.exp y →
      dist b p.2 ≤ U/960 → d.JumpTwins e hk X ν n p b U
        (earlierDecayFloor χ A (U/Real.exp y)) Z K D₁ D₂)
    (hp : ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → EarlierSupported t p u H₁)
    (hp' : ∀ (p : PT) {U : ℝ}, D₀*Real.exp y ≤ U → DriftCover g t p (U/2) U H₁)
    (hinput : ∀ (x : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U → d.jumpInputs e x U D γ g) :
    d.JumpRows e X k n (largePower θ (chosenPower ν) (2*n)) g₀ g H₁ κ η K₀ K₂ Z D K χ γ D₀ := by
  intro l hl' hl'' hl₀ p V
  have ha : 1 ≤ A := by linarith only [hA]
  have hH := (norm_nonneg _).trans hX
  have hs := d.jumpAllowed_meas e hD hD'
  have hg := hglobal hl₀ p
  constructor
  · intro u hu' hU hd
    obtain ⟨h₁,h₂,h₃⟩ := jump_delta_space q s.pos.le hu'
    have h₄ := hj p p.2 le_rfl (mul_le_mul_of_nonneg_right hD₀' (Real.exp_pos _).le)
      (by rw [dist_self];positivity)
    have h₅ := jump_separation t hl' hl'' hl₀ hr hA hZ hl hu h hX hc hu' hU hd
      hD hD' h₄ (hp p hd) h₁ h₂ h₃
    exact Twin.jump_point_transfer (hm:=(rawInfo W (testing (D₀*Real.exp y) p.2)).le)
      ha hH hs hrisk hg h₅
  intro u U hu' hU hu₁ hu₂ hd hW
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := jump_delta_local q n hχ hγ s.pos.le (Real.exp_pos y)
    ((mul_nonneg hu' (Real.exp_pos _).le).trans hU)
  have h₆ := jump_compare t hl' hl'' hl₀ hr hA hZ hl hu h hX hc hu' hU hW hD hD'
    (hj p p.1 hu₁ hu₂ hd) (hp' p hu₁) (hinput p.1 hu₁) hD'' h₁ h₂ h₃ h₄ h₅ hd
  exact Twin.jump_local_transfer (hm:=(rawInfo W (testing U p.1)).le) ha hH hs hrisk hg h₆

#print axioms jump_rows

end Board
end Gauge
end Critical.Shield.Method.Vary