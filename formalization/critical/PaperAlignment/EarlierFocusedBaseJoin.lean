import PaperAlignment.EarlierFocusedBaseRows

/-! Splice the polynomial initial estimates into the unrestricted linear-radius estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBaseJoinUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}

theorem jump_window_join {e : s.Shot y}
    (hk : k ≤ endIndex) (hH : 0 ≤ H₁)
    (hT : 2 ≤ T) (hb₀ : 1 ≤ F₀) (hD : 2 ≤ D₀)
    (ht : 0 < τ) (hρ : τ*F₀ ≤ ρ) (hδ : τ ≤ δ) (hg : τ ≤ γ₀)
    (hn : d.JumpInner e X k H₁ E D₀ ρ T F₀)
    (hb : d.JumpFar e X k H₁ K₀ E δ γ₀) :
    d.JumpRange e X k H₁ K₀ τ (2*T*Real.exp (τ*D₀)) := by
  intro l hl hl' hl₀ p V u hu S
  let Q := d.paperMajor X H₁ k
  have h₀' : 0 ≤ Q := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have hD₀ : 0 ≤ τ*D₀ := mul_nonneg ht.le (by linarith only [hD])
  have hB := hb hl' hl₀ p
  have he := hn hl' hl₀ p
  have hs : 0 ≤ Real.exp (-(K₀+2)*A)*H₁ := by positivity
  have hτ : τ ≤ ρ := (le_mul_of_one_le_right ht.le hb₀).trans hρ
  have hcost {v : ℝ} (h : τ*u - τ*D₀ ≤ ρ*v) :
      2*(T*(Real.exp (-(ρ*v))*Q)) ≤ S := by
    rw [←mul_assoc]
    exact (jump_cost_mono h₀' hT le_rfl h).trans (le_add_of_nonneg_right hs)
  have hcost' {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) (_hh : τ*u - τ*D₀ ≤ ρ*v)
      (hd : v*Real.exp y ≤ dist p.1 p.2) : Bound ν₀ 128 V (T*(Real.exp (-(ρ*v))*Q)) :=
    (he v hv hv').1 hd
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
  · by_cases hd : dist p.1 p.2 ≤ U/F₀
    · have h₁ := (he u hu hu').2 U hU hU₀ (le_of_not_ge hU') hd hW
      have h₂ : τ*u - τ*D₀ ≤ ρ*u := by linarith only [hD₀,mul_le_mul_of_nonneg_right hτ hu]
      exact h₁.mono ((le_mul_of_one_le_left h₁.pos (by norm_num : (1:ℝ) ≤ 2)).trans (hcost h₂))
    have hb' : 0 < F₀ := zero_lt_one.trans_le hb₀
    have hh : τ*u ≤ ρ*(u/F₀) := by
      rw [←mul_div_assoc,le_div_iff₀ hb',mul_right_comm]
      exact mul_le_mul_of_nonneg_right hρ hu
    refine hlocal (by positivity : 0 ≤ u/F₀) ((div_le_self hu hb₀).trans hu')
      ((sub_le_self _ hD₀).trans hh) ?_
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hU hb'.le).trans (le_of_not_ge hd)
  have h₁ := le_of_mul_le_mul_right (hU.trans (le_of_not_ge hU₀)) hr
  exact hlocal (le_refl 0) (hu.trans hu')
    (by linarith only [mul_le_mul_of_nonneg_left h₁ ht.le]) (by rw [zero_mul];exact dist_nonneg)


theorem jump_base_pace (a : PulseInitial q) (n : ℕ) {α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (hE : 16 ≤ E) (hδ : 0 < δ) (hg : 0 < γ₀) :
    ∃ ρ τ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ρ ≤ a.γ/2 ∧ ρ*E ≤ 1 ∧ ρ*earlierDilation n ≤ α ∧
      0 < τ ∧ τ*(earlierDilation n*240) ≤ ρ ∧ τ ≤ δ ∧ τ ≤ γ₀ := by
  let R := earlierDilation n
  let ρ := min (min η (a.γ/2)) (min (1/E) (α/R))
  let τ := min (ρ/(R*240)) (min δ γ₀)
  have he : 0 < E := by linarith only [hE]
  have hr : 0 < R := by unfold R earlierDilation;positivity
  have ha := a.pos
  have hρ : 0 < ρ := by unfold ρ;positivity
  have hτ : 0 < τ := by unfold τ;positivity
  have h₁ : ρ ≤ min (min η (a.γ/2)) (min (1/E) (α/R)) := le_rfl
  have h₂ : τ ≤ min (ρ/(R*240)) (min δ γ₀) := le_rfl
  simp only [le_min_iff] at h₁ h₂
  exact ⟨ρ,τ,hρ,h₁.1.1,h₁.1.2,(le_div_iff₀ he).mp h₁.2.1,(le_div_iff₀ hr).mp h₁.2.2,
    hτ,(le_div_iff₀ (by positivity : 0 < R*240)).mp h₂.1,h₂.2.1,h₂.2.2⟩

#print axioms jump_window_join

end Board
end Gauge
end Critical.Shield.Method.Vary