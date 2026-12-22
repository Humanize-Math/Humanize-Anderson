import PaperAlignment.PowerLensMildGain
import PaperAlignment.PowerLensMildPull
import PaperAlignment.PowerLensMildWindows
import PaperAlignment.PowerLensMildSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildJoinOriginiEarlierTrialStart7Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}


variable {σ : ℝ} (hσ : 0 < σ)

theorem mild_join_origin {e : s.Shot y} (hk : k < endIndex)
    (hX : TrialBudget s w (r₀) X H₁)
    (hl : rad k ≤ Real.exp y) (hs : Real.exp y ≤ (n₀)^(f+2)*(r₀))
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hρ : 0 < ρ) (hr : ρ ≤ η) (hδ : ρ ≤ δ)
    (hδ₀ : ρ ≤ δ₀) (hγ₀ : ρ ≤ γ₀) (hρ' : ρ*E ≤ 1) (hA : 1 ≤ A)
    (hglobal : ∀ {l : ℕ} (hl : l ≤ endIndex) (p : PT), Bound ν₀ 256 (d.shortRowEntry hσ hl X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H₁))
    (hrisk : (ν₀).real (d.jumpAllowed y ∅ ∅)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (hw : d.MildNearWindow e hσ k (f+2) κ η K₀)
    (hf : d.MildJumpFar hσ e X k H₁ K₀ E δ₀ γ₀)
    (j : ℕ)
    (hi : ∀ (p : PT) (v : ℝ), 0 ≤ v →
      let Z := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
      let S := A^j * Real.exp (-(δ*v)) * H₁ + Real.exp (-K₀*A)*H₁
      (v * Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 Z S) ∧
        Bound ν₀ 128 (fun z => Z z - (ν₀)[Z | (rawInfo W (testing (v*Real.exp y) p.1)).space] z) S) :
    d.MildRange hσ e X k H₁ K₀ ρ (mildFirstFactor φ m N θ A κ η f j) := by
  intro l _ hj hl₀ p V u hu S
  let T := mildFirstFactor φ m N θ A κ η f j
  let Q := d.paperMajor X H₁ k
  have ha := s.pos
  have hH := hX.nn
  have h₀' : 0 ≤ Q := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  by_cases hv : E*A ≤ u
  · have hT : 2 ≤ T := le_max_left _ _
    have ht : 0 ≤ T := le_trans (by norm_num : (0:ℝ) ≤ 2) hT
    have hg : Real.exp (-δ₀*u)*Q ≤ Real.exp (-(ρ*u))*Q :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hδ₀ hu))) h₀'
    have hh : Real.exp (-γ₀*u)*Q ≤ Real.exp (-(ρ*u))*Q :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hγ₀ hu))) h₀'
    have ht' : 0 ≤ Real.exp (-(ρ*u))*Q := by positivity
    obtain ⟨hb,hc⟩ := hf hj hl₀ p u hv
    refine ⟨fun hd => (hb hd).mono (add_le_add (hg.trans
      (le_mul_of_one_le_left ht' (by linarith only [hT] : 1 ≤ T))) le_rfl),
      fun U hU _ => (hc U hU).mono (add_le_add ?_ le_rfl)⟩
    exact mul_le_mul hT hh (by positivity) ht
  have he : ρ*u ≤ A := (mul_le_mul_of_nonneg_left (le_of_not_ge hv) hρ.le).trans (by
    rw [←mul_assoc]
    exact mul_le_of_le_one_left s.pos.le hρ')
  have hamt := mild_first_gain (κ:=κ) (d:=d) hk hH hl hs hQ hK hρ hr hδ hu he j
  have hm := hw X hX 0 (Nat.zero_le _) hs l (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hj⟩)
  let T₀ := A^j*Real.exp (-(δ*u))*H₁ + Real.exp (-K₀*A)*H₁
  have hi' : let Z := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
      (u * Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 Z T₀) ∧
      ∀ U : ℝ, u * Real.exp y ≤ U →
        Bound ν₀ 128 (fun z => Z z - (ν₀)[Z | (rawInfo W (testing U p.1)).space] z) T₀ := by
    intro Z
    refine ⟨(hi p u hu).1,?_⟩
    intro U hU
    have h₁ : u ≤ U/Real.exp y := (le_div_iff₀ (Real.exp_pos y)).mpr hU
    have h₂ := (hi p _ (hu.trans h₁)).2
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h₂
    exact h₂.mono (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h₁ (hρ.le.trans hδ))))
      (pow_nonneg ha.le j)) hH) le_rfl)
  obtain ⟨h₁,h₂⟩ := mild_from_origin (e:=e) hσ hl₀ hA hH (hglobal hl₀ p) hrisk hm hu hi'
  have hg : T*(Real.exp (-(ρ*u))*Q) ≤ S := le_add_of_nonneg_right (by positivity)
  exact ⟨fun hd => (h₁ hd).mono (hamt.1.trans hg),fun U hU hW =>
    (h₂ U hU hW).mono (hamt.2.trans hg)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
