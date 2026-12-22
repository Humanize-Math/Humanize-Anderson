import PaperAlignment.EarlierPanelBudget
import PaperAlignment.EarlierPanelResidual

/-! A single random envelope dominates all candidates, before and after the two-sample choice. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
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


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X




def earlierPanelAmount (g : TrueRule q) (A : ℝ) (n f : ℕ) (u H ε : ℝ) :=
  (↑(2*(2*n)+1:ℕ))*(earlierPanelPrice g A f u*H)+ε

def PanelCover {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (p : PT) (u H : ℝ) : Prop :=
  ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V
    (earlierPanelAmount g A n (largePower θ (chosenPower Z) (2*n)) u (d.paperMajor X H k) ((scaling w A (r₀) X)*Real.exp (-K₂*A))) ∧
    ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      z ∈ d.good → ∀ z' : ℕ → Ω,
      (∀ x ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g x z z') →
      ‖d.pointOld e hi X z p‖ ≤ V z

theorem earlier_panel_cover {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (p : PT)
    {u H : ℝ} (hH : 0 ≤ H)
    (h : ∀ a : Fin (2*(2*n)+1), Bound ν₀ 128 ((t.panel a).paired p (Real.exp y) g.κ)
      (radialCost (half_pos g.hκ)*(Real.exp y)^4*
        (Real.exp (-(g.κ/6*(u-1)))*(A^((largePower θ (chosenPower Z) (2*n)))*d.paperMajor X H k/(scaling w A (r₀) X)))))
    (Y : (ℕ → Ω) → ℝ) (hY : Bound ν₀ 256 Y (Real.exp (-K₂*A)))
    (hY' : ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
        let b := d.site hi
        let T := d.current hi hi X z
        pulseLoss (d.point e).S b.S (g.L*A^2) A g.γ*(b.S*‖T‖) ≤ (scaling w A (r₀) X) * Y z) :
    PanelCover t p u H := by
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < endIndex := (candidate_le (p := chosenPower Z) (θ := θ)
    (k := k) a.val).trans_lt hk
  let V (a : I) (z : ℕ → Ω) :=
    (scaling w A (r₀) X)*(pulsePrice (d.point e).S (d.site (hi a).le).S (g.L*A^2) A g.κ *
      (t.panel a).paired p (Real.exp y) g.κ z)
  have hc : ∀ a : I, Bound ν₀ 128 (V a) (earlierPanelPrice g A (largePower θ (chosenPower Z) (2*n)) u*d.paperMajor X H k) :=
    fun a => earlier_panel_unit (t:=t) a p hH (h a)
  have hσ : 0 < (scaling w A (r₀) X) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hw := (hY.limit (by decide : 128 ≤ 256)).scale (scaling w A (r₀) X)
  rw [Real.norm_of_nonneg hσ.le] at hw
  have hb := Bound.uniform_sum (T:=fun a z => ‖V a z‖) (by decide)
    Finset.univ (fun a _ => (hc a).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hb
  refine ⟨_,hb.add hw (by decide),?_⟩
  have hu := ae_all_iff.mpr (fun a : I => (t.panel a).paired_bill t.slender g e)
  filter_upwards [hY',hu] with z hz ht a j hj hg z' hcol
  refine (ht a (d.safe _ (hi a) hg) p z' hcol).trans (add_le_add ?_ (hz a))
  exact (le_abs_self (V a z)).trans (Finset.single_le_sum (f:=fun a => ‖V a z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

#print axioms earlier_panel_cover
end Board
end Gauge
end Critical.Shield.Method.Vary