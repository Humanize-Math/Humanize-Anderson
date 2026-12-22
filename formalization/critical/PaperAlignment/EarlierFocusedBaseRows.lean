import PaperAlignment.EarlierFocusedBase

/-! Whole-law comparison in the first window without discarding the earlier motion terms. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBaseRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def JumpInner (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k : ℕ)
    (H E D₀ ρ T b : ℝ) :=
  ∀ {l : ℕ}, l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u → u ≤ E*A →
      let S := T*(Real.exp (-(ρ*u))*d.paperMajor X H k)
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, u*Real.exp y ≤ U → D₀*Real.exp y ≤ U → U ≤ E*A*Real.exp y →
        dist p.1 p.2 ≤ U/b →
        (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
          Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) S

theorem jump_base_rows {e : s.Shot y} (hk : k < endIndex)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hl : rad k ≤ Real.exp y) (hs : Real.exp y ≤ (n₀)^(f+2)*(r₀))
    (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hρ : 0 < ρ) (hr : ρ ≤ η) (hδ : ρ ≤ a₀.γ/2)
    (hρ' : ρ*E ≤ 1) (hχ : ρ*earlierDilation n ≤ δ) (hE : E ≤ A) (hA : 1 ≤ A)
    (hp : d.EarlierStartRows e a₀ k (f+2) g₁ κ η K₀)
    (hc : ∀ {U : ℝ}, D₀*Real.exp y ≤ U → U ≤ A^3*Real.exp y →
      d.EarlierFirstRows e D₁ D₂ a₀ k (f+2) g₁ κ η K₀ U (U/earlierDilation n) δ S)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hrisk : (ν₀).real (d.jumpAllowed y D₁ D₂)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (hglobal : ∀ {l : ℕ} (hl : l ≤ endIndex) (p : PT), Bound ν₀ 256 (d.rowEntry hl X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H₁)) :
    d.JumpInner e X k H₁ E D₀ ρ (jumpBaseFactor φ m a₀ N θ A κ η S f g₁)
      (earlierDilation n*240) := by
  intro l hj hl₀ p V u hu hv T
  have he : ρ*u ≤ A := (mul_le_mul_of_nonneg_left hv hρ.le).trans (by
    rw [←mul_assoc]
    exact mul_le_of_le_one_left s.pos.le hρ')
  have hamt := jump_base_estimates (δ:=δ) (d:=d) (hk:=hk) (κ:=κ) (S:=S) (g₁:=g₁) hX
    hl hs hQ hK hρ hr hδ hu he
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let S₁ := d.jumpAllowed y D₁ D₂
  have hS : S₁ ⊆ S₀ := Set.inter_subset_left
  have hm : MeasurableSet S₁ := d.jumpAllowed_meas e hD hD'
  have hg := hglobal hl₀ p
  have hH := (norm_nonneg _).trans hX
  constructor
  · intro hd
    have hu₀ := (hp l hj hl₀ X hX p hu hd).indicator (d.room.self_of_nhds.safe_meas e.bound)
    refine Bound.mono (Twin.jump_point_transfer (hm:=(rawInfo W (testing 0 p.1)).le)
      hA hH hm hrisk hg ?_) hamt.1
    have hi := hu₀.lift _ (Twin.first ν₀ (rawInfo W (testing 0 p.1)).le)
    refine (hi.capped.mono_measure Measure.restrict_le_self).major ?_
    filter_upwards [ae_restrict_mem (hm.prod hm)] with z hz
    change ‖V z.1‖ ≤ ‖S₀.indicator V z.1‖
    rw [indicator_of_mem (hS hz.1)]
  intro U hU hU₀ hU₁ hd hw
  have hA₁ : E*A ≤ A^3 := by
    refine le_trans ?_ (pow_le_pow_right₀ hA (by decide : 2 ≤ 3))
    rw [sq];exact mul_le_mul_of_nonneg_right hE s.pos.le
  have hd' : dist p.1 p.2 ≤ U/earlierDilation n/240 := by rwa [div_div]
  obtain ⟨Y,hY,hy⟩ := hc hU₀ (hU₁.trans (mul_le_mul_of_nonneg_right hA₁
    (Real.exp_pos _).le)) l hj hl₀ X hX p u hu hU hw
  have h₁ : 0 < earlierDilation n := by unfold earlierDilation;positivity
  have h₂ : ρ*u ≤ δ*(U/earlierDilation n/Real.exp y) := by
    rw [div_div,←mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ = ρ*earlierDilation n*(u*Real.exp y) := by ring
      _ ≤ δ*U := mul_le_mul hχ hU (by positivity) ((mul_pos hρ h₁).le.trans hχ)
  have he' := hamt.2 _ h₂
  unfold earlierFirstAmount at hY
  simp only [if_pos hd'] at hY
  refine Bound.mono (Twin.jump_local_transfer (hm:=(rawInfo W (testing U p.1)).le)
    hA hH hm hrisk hg ?_) he'
  let μ := twins W (testing U p.1)
  have hμ : μ.restrict (S₁ ×ˢ S₁) ≤ μ.restrict (S₀ ×ˢ S₀) :=
    Measure.restrict_mono (Set.prod_mono hS hS) le_rfl
  refine ⟨Y,hY.mono_measure hμ,?_⟩
  filter_upwards [ae_restrict_mem (hm.prod hm),ae_mono hμ hy] with z hz hy
  exact hy hz.1.2.1.2 hz.2.2.1.2 hz.1.2.2 hz.2.2.2

#print axioms jump_base_rows

end Board
end Gauge
end Critical.Shield.Method.Vary