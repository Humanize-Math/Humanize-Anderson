import PaperAlignment.PowerLensMildSupport
import PaperAlignment.PowerLensMildSums
import PaperAlignment.PowerLensMildWindows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildRangesearlierFocusedJoinedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} 
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {g₀ : BriefFullRule q hσ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

variable {T τ : ℝ}

theorem mild_ranges {e : s.Shot y}
    (hk : k ≤ endIndex) (hH : 0 ≤ H₁) (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hP : MildPace hσ uσ g₀ g n η χ γ E ρ) (hZ : 0 ≤ Z₀)
    (_hE : 16 ≤ E) (hA : E ≤ A) (hD : 2 ≤ D₀)
    (ht : 0 < τ) (hρ : τ ≤ ρ/960) (hδ : τ ≤ δ) (hg : τ ≤ γ₀)
    (hn : d.MildJumpRows hσ uσ e X k n f g₀ g H₁ κ η K₀ K₀ (Z₀*d.paperMajor X H₁ k) D L χ γ D₀)
    (hb : d.MildJumpFar hσ e X k H₁ K₀ E δ γ₀) :
    let T := mildShortFactor hσ uσ φ m g₀ g N θ A κ η ρ Z₀ D L n f
    d.MildRange hσ e X k H₁ K₀ τ (2*T*Real.exp (τ*D₀)) := by
  intro T l hl hl' hl₀ p V u hu S
  let Q := d.paperMajor X H₁ k
  have h₀' : 0 ≤ Q := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have hT : 2 ≤ T := le_max_left _ _
  have hD₀ : 0 ≤ τ*D₀ := mul_nonneg ht.le (by linarith only [hD])
  have hA₂ : E*A ≤ A^2 := by rw [sq];exact mul_le_mul_of_nonneg_right hA s.pos.le
  have hB := hb hl' hl₀ p
  have hshort {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) :=
    mild_short_amount hσ uσ (D:=D) (L:=L) (κ:=κ) (f:=f) hk hH hQ hK hP hZ hv hv'
  have he := hn hl hl' hl₀ p
  have hs : 0 ≤ Real.exp (-(K₀+2)*A)*H₁ := by positivity
  have hτ : τ ≤ ρ := by linarith only [hρ,ht]
  have hcost {v : ℝ} (h : τ*u - τ*D₀ ≤ ρ*v) :
      2*(T*(Real.exp (-(ρ*v))*Q)) ≤ S := by
    rw [←mul_assoc]
    exact (jump_cost_mono h₀' hT le_rfl h).trans (le_add_of_nonneg_right hs)
  have hcost' {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) (_hh : τ*u - τ*D₀ ≤ ρ*v)
      (hd : v*Real.exp y ≤ dist p.1 p.2) : Bound ν₀ 128 V (T*(Real.exp (-(ρ*v))*Q)) :=
    (he.1 v hv (hv'.trans hA₂) hd).mono (hshort hv hv').1
  constructor
  · intro hd
    by_cases h : E*A ≤ u
    · have h₁ := jump_cost_mono h₀' hT (by linarith only [hT] : (1:ℝ) ≤ 2*T)
        (by linarith only [hD₀,mul_le_mul_of_nonneg_right hδ hu] : τ*u - τ*D₀ ≤ δ*u)
      rw [one_mul,←neg_mul δ] at h₁
      exact ((hB u h).1 hd).mono (add_le_add h₁ le_rfl)
    have h₁ : τ*u - τ*D₀ ≤ ρ*u := by linarith only [hD₀,mul_le_mul_of_nonneg_right hτ hu]
    have h₂ := hcost' hu (le_of_not_ge h) h₁ hd
    exact h₂.mono ((le_mul_of_one_le_left h₂.pos (by norm_num : (1:ℝ) ≤ 2)).trans (hcost h₁))
  intro U hU hW
  have hr := Real.exp_pos y
  by_cases hU' : E*A*Real.exp y ≤ U
  · let v := max (E*A) u
    have hv : u ≤ v := le_max_right _ _
    have hv' : v*Real.exp y ≤ U := by unfold v;rw [max_mul_of_nonneg _ _ hr.le];exact max_le hU' hU
    have h₁ := jump_cost_mono h₀' hT (by linarith only [hT] : (2:ℝ) ≤ 2*T)
      (by linarith only [hD₀,mul_le_mul hg hv hu (ht.le.trans hg)] : τ*u - τ*D₀ ≤ γ₀*v)
    rw [←neg_mul γ₀] at h₁
    exact ((hB v (le_max_left _ _)).2 U hv').mono (add_le_add h₁ le_rfl)
  have hu' : u ≤ E*A := le_of_mul_le_mul_right (hU.trans (le_of_not_ge hU')) hr
  have hlocal {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) (hh : τ*u - τ*D₀ ≤ ρ*v)
      (hd : v*Real.exp y ≤ dist p.1 p.2) :=
    (Twin.jump_cond_cost (rawInfo W (testing U p.1)).le (hcost' hv hv' hh hd)).mono (hcost hh)
  by_cases hU₀ : D₀*Real.exp y ≤ U
  · by_cases hd : dist p.1 p.2 ≤ U/960
    · have h₁ := (he.2 u U hu hU hU₀ ((le_of_not_ge hU').trans
        (mul_le_mul_of_nonneg_right hA₂ hr.le)) hd hW).mono ((hshort hu hu').2 _ U hr hU)
      have h₂ : τ*u - τ*D₀ ≤ ρ*u := by linarith only [hD₀,mul_le_mul_of_nonneg_right hτ hu]
      exact h₁.mono ((le_mul_of_one_le_left h₁.pos (by norm_num : (1:ℝ) ≤ 2)).trans (hcost h₂))
    exact hlocal (by positivity : 0 ≤ u/960) (by linarith only [hu,hu'])
      (by linarith only [hD₀,mul_le_mul_of_nonneg_right hρ hu])
      (by linarith only [hU,le_of_not_ge hd])
  have h₁ := le_of_mul_le_mul_right (hU.trans (le_of_not_ge hU₀)) hr
  exact hlocal (le_refl 0) (hu.trans hu')
    (by linarith only [mul_le_mul_of_nonneg_left h₁ ht.le]) (by rw [zero_mul];exact dist_nonneg)
end Board
end Gauge
end Critical.Shield.Method.Vary
end
