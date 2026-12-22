import PaperAlignment.EarlierFocusedSee
import PaperAlignment.EarlierDriftMerge

/-! At a common restart the boundary term, all insertions and every subsequent motion pay one resampling estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedLocalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem jump_vacancy {i : ℕ} (hk : k < endIndex) (hA : 10 ≤ A)
    (h : d.room.self_of_nhds.Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) :
    d.room.self_of_nhds.Vacant z x (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) := by
  intro l hl ht a ha
  exact h l hl ht a (ha.trans (add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [hA] : 1 ≤ A) (by decide)) (d.fit.pos hk).le) le_rfl))

def jumpAllowed (d : Board s w N θ M) (y : ℝ) (D₁ D₂ : Set (ℕ → Ω)) :=
  d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ (d.good ∩ D₁ᶜ ∩ D₂ᶜ)

theorem jumpAllowed_meas (d : Board s w N θ M) (e : s.Shot y)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂) :
    MeasurableSet (d.jumpAllowed y D₁ D₂) :=
  (d.room.self_of_nhds.safe_meas e.bound).inter ((d.measured.inter hD.compl).inter hD'.compl)

theorem jump_compare {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (t : d.TrueTable hk e X ν n g₀ K₂) {l : ℕ} (hl' : k ≤ l) (hl'' : l ≤ k+1) (hl₀ : l ≤ endIndex)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.NearWindow e k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad (candidate θ (chosenPower ν) k a))
    (h₀' : 0 ≤ u) (hU : u*Real.exp y ≤ U)
    (hW : motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hj : d.JumpTwins e hk X ν n p p.1 U F Z K D₁ D₂)
    (h' : DriftCover g t p (U/2) U H₁)
    (hinput : ∀ᵐ z ∂twins W (testing U p.1),
      z.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      z.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        g.test d.room.self_of_nhds e.bound e.arc (U/2) p.1 z.1 z.2 ∧
        d.NearInputs e 0 p.1 (U/2) (D*Real.exp (-(γ*(U/2/Real.exp y)))) z.1 z.2)
    (hD₀ : 0 ≤ D) (hE : 0 ≤ E) (he : E ≤ 1) (hF : F ≤ E)
    (hδ : Real.exp (-(earlierDecay q*(U/focusDivisor n/Real.exp y/10))) ≤ E)
    (hγ : Real.exp (-(γ/2*(U/2/Real.exp y))) ≤ E) (hd : dist p.1 p.2 ≤ U/960) :
    let S := d.jumpAllowed y D₁ D₂
    let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
    let L := d.motionAmount X H₁ κ η (↑(2*((largePower θ (chosenPower ν) (2*n))+2):ℕ)) K₀ u k
    let P₀ := driftAmount g A n (largePower θ (chosenPower ν) (2*n)) (U/2/Real.exp y)
      (d.paperMajor X H₁ k) (H₁*Real.exp (-K₂*A))
    Capped μ 128 (fun z => d.rowEntry hl₀ X e.bound e.arc p z.1 - d.rowEntry hl₀ X e.bound e.arc p z.2)
      (P₀ + ‖focusJumpChange (earlierC q) D K*E‖*Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L)) := by
  intro S μ L P₀
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  have hS : S ⊆ S₀ := Set.inter_subset_left
  have hm : μ ≤ (twins W (testing U p.1)).restrict (S₀ ×ˢ S₀) :=
    Measure.restrict_mono (Set.prod_mono hS hS) le_rfl
  have hs : MeasurableSet S := d.jumpAllowed_meas e hD hD'
  have hu₀ := (mul_nonneg h₀' (Real.exp_pos _).le).trans hU
  obtain ⟨V,hV,hv⟩ := h'
  obtain ⟨J,hJ,hj⟩ := hj
  obtain ⟨T,hT,ht⟩ := earlier_window_difference hk hl' hl'' h hX hc p h₀' hU hW
  have hb := (hV.add (hJ.scale (focusJumpChange (earlierC q) D K*E)) (by decide)).add hT (by decide)
  refine ⟨_,hb.mono_measure hm,?_⟩
  filter_upwards [ae_restrict_mem (hs.prod hs),ae_mono hm hv,ae_mono hm hj,ae_mono hm ht,
      ae_restrict_of_ae hinput] with z hz hv hj ht he'
  obtain ⟨a,hal,hau,hcomp,hv'⟩ := hj hz.1.2.1.1 hz.2.2.1.1 hz.1.2.1.2 hz.2.2.1.2 hz.1.2.2 hz.2.2.2
  obtain ⟨hs₀,hn⟩ := he' hz.1.1 hz.2.1
  have hw : dist p.1 p.2 ≤ U/2/240 := by linarith only [hd,hu₀]
  have hc' := hcomp D γ (U/2) E hD₀ hE he hF hδ hγ hw hn
  have hu' := earlier_drift_symmetry (p:=p) (z:=z.1) (z':=z.2) t hr hA hZ hl hu a hal hau
    (fun v hw x hx => jump_vacancy (d:=d) hk hA ((hv' v hw).1 x hx)) p.1 (U/2) (by positivity) hs₀
  obtain ⟨hj,hj'⟩ := hu'.2 (by rw [dist_self];positivity) hw
  let i := candidate θ (chosenPower ν) k a
  have hi : i ≤ k := candidate_le _
  have he₀ := hi.trans hk.le
  have hQ (v) (ha : v = z.1 ∨ v = z.2) : d.rowEntry hl₀ X e.bound e.arc p v =
      d.pointOld e he₀ X v p - d.jumpEdge e he₀ X v p + d.annularEntry e i l X p v := by
    rw [rowEntry,d.runningRow_block]
    exact (hv' v ha).2.2.2 l (hi.trans hl') hl₀
  rw [hQ z.1 (.inl rfl),hQ z.2 (.inr rfl),add_sub_add_comm,sub_sub_sub_comm]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hv a hj hj') ?_)) (ht a))
  exact hc'.trans_eq (by rw [smul_eq_mul];ring)

end Board
end Gauge
end Critical.Shield.Method.Vary