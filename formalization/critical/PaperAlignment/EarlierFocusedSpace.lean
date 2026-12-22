import PaperAlignment.EarlierFocusedLocal
import PaperAlignment.EarlierPanelWindows

/-! Separation of the actual row on the first marginal of the coupling. Both exceptional sets remain explicit. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedSpaceUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def jumpSpacePrice (C u E : ℝ) := if 1 ≤ u then 9*C^2*E else 3*C^2

theorem jump_separation {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (t : d.TrueTable hk e X ν n g₀ K₂) {l : ℕ} (hl' : k ≤ l) (hl'' : l ≤ k+1) (hl₀ : l ≤ endIndex)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.NearWindow e k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad (candidate θ (chosenPower ν) k a))

    (h₀' : 0 ≤ u) (hU : u ≤ A^2) (hd : u*Real.exp y ≤ dist p.1 p.2)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hj : d.JumpTwins e hk X ν n p p.2 U F Z K D₁ D₂)
    (h' : EarlierSupported t p u H₁)
    (hE : Real.exp (-A) ≤ E) (he : E ≤ 1) (hδ : Real.exp (-(earlierDecay q*(u/10))) ≤ E) :
    let S := d.jumpAllowed y D₁ D₂
    let μ := (twins W (testing U p.2)).restrict (S ×ˢ S)
    let L := d.motionAmount X H₁ κ η (↑(2*((largePower θ (chosenPower ν) (2*n))+2):ℕ)) K₀ u k
    let P₀ := earlierPanelAmount g₀ A n (largePower θ (chosenPower ν) (2*n)) u
      (d.paperMajor X H₁ k) (H₁*Real.exp (-K₂*A))
    Capped μ 128 (fun z => d.rowEntry hl₀ X e.bound e.arc p z.1)
      (P₀ + ‖jumpSpacePrice (earlierC q) u E‖*Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*L) := by
  intro S μ L P₀
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  have hS : S ⊆ S₀ := Set.inter_subset_left
  have hm : μ ≤ (twins W (testing U p.2)).restrict (S₀ ×ˢ S₀) :=
    Measure.restrict_mono (Set.prod_mono hS hS) le_rfl
  have hs : MeasurableSet S := d.jumpAllowed_meas e hD hD'

  obtain ⟨V,hV,hv⟩ := h'
  obtain ⟨J,hJ,hj⟩ := hj
  obtain ⟨T,hT,ht⟩ := earlier_window_sum hk hl' hl'' h hX hc p h₀' hd
  have ha := Twin.first ν₀ (rawInfo W (testing U p.2)).le
  have hS₀ : MeasurableSet S₀ := d.room.self_of_nhds.safe_meas e.bound
  have hV' := (hV.lift _ ha).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have hT' := ((hT.indicator hS₀).lift _ ha).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have hb := (hV'.add ((hJ.scale (jumpSpacePrice (earlierC q) u E)).mono_measure hm)
    (by decide)).add hT' (by decide)
  refine ⟨_,hb,?_⟩
  filter_upwards [ae_restrict_mem (hs.prod hs),ae_restrict_of_ae (ha.quasiMeasurePreserving.ae hv),
    ae_mono hm hj] with z hz hv hj
  obtain ⟨a,hal,hau,_,hv'⟩ := hj hz.1.2.1.1 hz.2.2.1.1 hz.1.2.1.2 hz.2.2.1.2 hz.1.2.2 hz.2.2.2
  obtain ⟨hvac,hsize,hsep,hrow⟩ := hv' z.1 (.inl rfl)
  let i := candidate θ (chosenPower ν) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans_lt hk
  obtain ⟨_,hl₁,hu₁⟩ := d.shot_between hk hl hu
  have hi'' := (d.level_le hk.le hi hr).trans hl₁
  have hb₀ := (d.point_ratios hi'.le e hA hZ hal hau).1
  have hc' (x : UnitTorus) (h : x ∈ ({p.1,p.2} : Set UnitTorus)) :
      ColumnsAt (d:=d) e hi'.le g₀ x z.1 z.1 := by
    have hh := d.point_vacant hi'.le hu hu₁ (jump_vacancy (d:=d) hk hA (hvac x h))
    have h₁ := g₀.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi'.le).arc e.arc (by linarith only [hA]) t.slender hb₀ x z.1 hh
    exact ⟨h₁.1,fun v R hR hx => h₁.2 hR hx z.1 hh⟩
  have hj' : ‖d.jumpEdge e hi'.le X z.1 p‖ ≤ jumpSpacePrice (earlierC q) u E * J z := by
    unfold jumpSpacePrice
    split_ifs with h
    · have hδ' : Real.exp (-(earlierDecay q*((u*Real.exp y)/Real.exp y/10))) ≤ E := by
        rwa [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      exact (hsep _ _ (le_mul_of_one_le_left (Real.exp_pos _).le h)
        (mul_le_mul_of_nonneg_right hU (Real.exp_pos _).le) hd hE he hδ').trans_eq (by ring)
    exact hsize
  have hQ : d.rowEntry hl₀ X e.bound e.arc p z.1 =
      d.pointOld e hi'.le X z.1 p - d.jumpEdge e hi'.le X z.1 p + d.annularEntry e i l X p z.1 := by
    rw [rowEntry,d.runningRow_block]
    exact hrow l (hi.trans hl') hl₀
  change ‖d.rowEntry hl₀ X e.bound e.arc p z.1‖ ≤ V z.1 +
    jumpSpacePrice (earlierC q) u E * J z + S₀.indicator T z.1
  rw [hQ,Set.indicator_of_mem (hS hz.1)]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hv a hz.1.2.1.1 z.1 hc') hj')) (ht z.1 a))

end Board
end Gauge
end Critical.Shield.Method.Vary