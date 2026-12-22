import PaperAlignment.PowerLensMildWindows
import PaperAlignment.PowerLensMildRate
import PaperAlignment.EarlierBriefDrift
import PaperAlignment.PowerLensMildRaw
import PaperAlignment.EarlierTrialAll
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSeparateiEarlierTrialAll0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
theorem mild_chosen_separation {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (b : BriefFullRule q hσ) (hd₀ : 1/σ+1 ≤ A)
    (t : d.TrueTable hk e X ν n g₀ K₂) {l : ℕ} (hl' : k ≤ l) (hl'' : l ≤ k+1) (hl₀ : l ≤ endIndex)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.MildNearWindow e hσ k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H₁)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad (candidate θ (chosenPower ν) k a))

    (h₀' : 0 ≤ u) (hU : u ≤ A^2) (hd : u*Real.exp y ≤ dist p.1 p.2)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hj : d.MildTwins hσ uσ e hk X ν n p p.2 U F Z K D₁ D₂)
    (h' : BriefSupported b t p u H₁)
    (hE : Real.exp (-A) ≤ E) (he : E ≤ 1) (hδ : Real.exp (-(lensDecay q hσ uσ*(u/10))) ≤ E) :
    let S := d.jumpAllowed y D₁ D₂
    let μ := (twins W (testing U p.2)).restrict (S ×ˢ S)
    let L := d.motionAmount X H₁ κ η (↑(2*((largePower θ (chosenPower ν) (2*n))+2):ℕ)) K₀ u k
    let P₀ := briefPanelAmount b A n (largePower θ (chosenPower ν) (2*n)) u
      (d.paperMajor X H₁ k) (H₁*Real.exp (-K₂*A))
    Capped μ 128 (fun z => d.shortRowEntry hσ hl₀ X e.bound e.arc p z.1)
      (P₀ + ‖jumpSpacePrice (lensRawC q hσ uσ) u E‖*Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*L) := by
  intro S μ L P₀
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  have hS : S ⊆ S₀ := Set.inter_subset_left
  have hm : μ ≤ (twins W (testing U p.2)).restrict (S₀ ×ˢ S₀) :=
    Measure.restrict_mono (Set.prod_mono hS hS) le_rfl
  have hs : MeasurableSet S := d.jumpAllowed_meas e hD hD'

  obtain ⟨V,hV,hv⟩ := h'
  obtain ⟨J,hJ,hj⟩ := hj
  obtain ⟨T,hT,ht⟩ := mild_window_sum hσ hk hl' hl'' h hX hc p h₀' hd
  have ha := Twin.first ν₀ (rawInfo W (testing U p.2)).le
  have hS₀ : MeasurableSet S₀ := d.room.self_of_nhds.safe_meas e.bound
  have hV' := (hV.lift _ ha).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have hT' := ((hT.indicator hS₀).lift _ ha).mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))
  have hb := (hV'.add ((hJ.scale (jumpSpacePrice (lensRawC q hσ uσ) u E)).mono_measure hm)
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
  have hb₀ := d.brief_scale_separation hi'.le e hA hZ hσ hd₀ hau
  have hc' (x : UnitTorus) (h : x ∈ ({p.1,p.2} : Set UnitTorus)) :
      BriefColumnsAt (d:=d) e hi'.le b x z.1 z.1 := by
    have hh := d.point_vacant hi'.le hu hu₁ (jump_vacancy (d:=d) hk hA (hvac x h))
    have h₁ := b.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi'.le).arc e.arc (by linarith only [hA]) t.slender hb₀ x z.1 hh
    exact ⟨h₁.1,fun v R hR hx => h₁.2 hR hx z.1 hh⟩
  have hj' : ‖d.shortJumpEdge e hσ hi'.le X z.1 p‖ ≤ jumpSpacePrice (lensRawC q hσ uσ) u E * J z := by
    unfold jumpSpacePrice
    split_ifs with h
    · have hδ' : Real.exp (-(lensDecay q hσ uσ*((u*Real.exp y)/Real.exp y/10))) ≤ E := by
        rwa [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      exact (hsep _ _ (le_mul_of_one_le_left (Real.exp_pos _).le h)
        (mul_le_mul_of_nonneg_right hU (Real.exp_pos _).le) hd hE he hδ').trans_eq (by ring)
    exact hsize
  have hQ : d.shortRowEntry hσ hl₀ X e.bound e.arc p z.1 =
      d.shortPointOld e hσ hi'.le X z.1 p - d.shortJumpEdge e hσ hi'.le X z.1 p + d.shortAnnularEntry hσ e i l X p z.1 := by
    rw [shortRowEntry,d.runningRow_block]
    exact hrow l (hi.trans hl') hl₀
  change ‖d.shortRowEntry hσ hl₀ X e.bound e.arc p z.1‖ ≤ V z.1 +
    jumpSpacePrice (lensRawC q hσ uσ) u E * J z + S₀.indicator T z.1
  rw [hQ,Set.indicator_of_mem (hS hz.1)]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hv a hz.1.2.1.1 z.1 hc') hj')) (ht z.1 a))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildCompareiEarlierTrialAll1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
theorem mild_jump_compare {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (b : BriefFullRule q hσ) (hd₀ : 1/σ+1 ≤ A)
    (t : d.TrueTable hk e X ν n g₀ K₂) {l : ℕ} (hl' : k ≤ l) (hl'' : l ≤ k+1) (hl₀ : l ≤ endIndex)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.MildNearWindow e hσ k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H₁)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad (candidate θ (chosenPower ν) k a))
    (h₀' : 0 ≤ u) (hU : u*Real.exp y ≤ U)
    (hW : motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U)
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hj : d.MildTwins hσ uσ e hk X ν n p p.1 U F Z K D₁ D₂)
    (h' : BriefDriftCover g hσ t p (U/2) U H₁)
    (hinput : ∀ᵐ z ∂twins W (testing U p.1),
      z.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      z.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        g.briefTest hσ d.room.self_of_nhds e.bound e.arc (U/2) p.1 z.1 z.2 ∧
        d.MildNearInputs e hσ 0 p.1 (U/2) (D*Real.exp (-(γ*(U/2/Real.exp y)))) z.1 z.2)
    (hD₀ : 0 ≤ D) (hE : 0 ≤ E) (he : E ≤ 1) (hF : F ≤ E)
    (hδ : Real.exp (-(lensDecay q hσ uσ*(U/focusDivisor n/Real.exp y/10))) ≤ E)
    (hγ : Real.exp (-(γ/2*(U/2/Real.exp y))) ≤ E) (hd : dist p.1 p.2 ≤ U/960) :
    let S := d.jumpAllowed y D₁ D₂
    let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
    let L := d.motionAmount X H₁ κ η (↑(2*((largePower θ (chosenPower ν) (2*n))+2):ℕ)) K₀ u k
    let P₀ := driftAmount g A n (largePower θ (chosenPower ν) (2*n)) (U/2/Real.exp y)
      (d.paperMajor X H₁ k) (H₁*Real.exp (-K₂*A))
    Capped μ 128 (fun z => d.shortRowEntry hσ hl₀ X e.bound e.arc p z.1 - d.shortRowEntry hσ hl₀ X e.bound e.arc p z.2)
      (P₀ + ‖focusJumpChange (lensRawC q hσ uσ) D K*E‖*Z + ((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L)) := by
  intro S μ L P₀
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  have hS : S ⊆ S₀ := Set.inter_subset_left
  have hm : μ ≤ (twins W (testing U p.1)).restrict (S₀ ×ˢ S₀) :=
    Measure.restrict_mono (Set.prod_mono hS hS) le_rfl
  have hs : MeasurableSet S := d.jumpAllowed_meas e hD hD'
  have hu₀ := (mul_nonneg h₀' (Real.exp_pos _).le).trans hU
  obtain ⟨V,hV,hv⟩ := h'
  obtain ⟨J,hJ,hj⟩ := hj
  obtain ⟨T,hT,ht⟩ := mild_window_difference hσ hk hl' hl'' h hX hc p h₀' hU hW
  have hb := (hV.add (hJ.scale (focusJumpChange (lensRawC q hσ uσ) D K*E)) (by decide)).add hT (by decide)
  refine ⟨_,hb.mono_measure hm,?_⟩
  filter_upwards [ae_restrict_mem (hs.prod hs),ae_mono hm hv,ae_mono hm hj,ae_mono hm ht,
      ae_restrict_of_ae hinput] with z hz hv hj ht he'
  obtain ⟨a,hal,hau,hcomp,hv'⟩ := hj hz.1.2.1.1 hz.2.2.1.1 hz.1.2.1.2 hz.2.2.1.2 hz.1.2.2 hz.2.2.2
  obtain ⟨hs₀,hn⟩ := he' hz.1.1 hz.2.1
  have hw : dist p.1 p.2 ≤ U/2/240 := by linarith only [hd,hu₀]
  have hc' := hcomp D γ (U/2) E hD₀ hE he hF hδ hγ hw hn
  have hu' := brief_drift_symmetry (p:=p) (z:=z.1) (z':=z.2) b t hd₀ hr hA hZ hl hu a hal hau
    (fun v hw x hx => jump_vacancy (d:=d) hk hA ((hv' v hw).1 x hx)) p.1 (U/2) (by positivity) hs₀
  obtain ⟨hj,hj'⟩ := hu'.2 (by rw [dist_self];positivity) hw
  let i := candidate θ (chosenPower ν) k a
  have hi : i ≤ k := candidate_le _
  have he₀ := hi.trans hk.le
  have hQ (v) (ha : v = z.1 ∨ v = z.2) : d.shortRowEntry hσ hl₀ X e.bound e.arc p v =
      d.shortPointOld e hσ he₀ X v p - d.shortJumpEdge e hσ he₀ X v p + d.shortAnnularEntry hσ e i l X p v := by
    rw [shortRowEntry,d.runningRow_block]
    exact (hv' v ha).2.2.2 l (hi.trans hl') hl₀
  rw [hQ z.1 (.inl rfl),hQ z.2 (.inr rfl),add_sub_add_comm,sub_sub_sub_comm]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hv a hj hj') ?_)) (ht a))
  exact hc'.trans_eq (by rw [smul_eq_mul];ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSelectiEarlierTrialAll2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {χ D₀ : ℝ}

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
theorem mild_jump_rows {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (b : BriefFullRule q hσ) (hd₀ : 1/σ+1 ≤ A)
    (t : d.TrueTable hk e X ν n g₀ K₂)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.MildNearWindow e hσ k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H₁)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad (candidate θ (chosenPower ν) k a))
    (hD : MeasurableSet D₁) (hD' : MeasurableSet D₂)
    (hrisk : (ν₀).real (d.jumpAllowed y D₁ D₂)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (hglobal : ∀ {l : ℕ} (hl : l ≤ endIndex) (p : PT), Bound ν₀ 256 (d.shortRowEntry hσ hl X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H₁))
    (hD₀ : 0 ≤ D₀) (hD₀' : D₀ ≤ A^2) (hχ : 0 < χ) (hγ : 0 < γ) (hD'' : 0 ≤ D)
    (hj : ∀ (p : PT) (b : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U → U ≤ A^2*Real.exp y →
      dist b p.2 ≤ U/960 → d.MildTwins hσ uσ e hk X ν n p b U
        (earlierDecayFloor χ A (U/Real.exp y)) Z K D₁ D₂)
    (hp : ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → BriefSupported b t p u H₁)
    (hp' : ∀ (p : PT) {U : ℝ}, D₀*Real.exp y ≤ U → BriefDriftCover g hσ t p (U/2) U H₁)
    (hinput : ∀ (x : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U → d.mildInputs hσ e x U D γ g) :
    d.MildJumpRows hσ uσ e X k n (largePower θ (chosenPower ν) (2*n)) b g H₁ κ η K₀ K₂ Z D K χ γ D₀ := by
  intro l hl' hl'' hl₀ p V
  have ha : 1 ≤ A := by linarith only [hA]
  have hH := hX.nn
  have hs := d.jumpAllowed_meas e hD hD'
  have hg := hglobal hl₀ p
  constructor
  · intro u hu' hU hd
    obtain ⟨h₁,h₂,h₃⟩ := mild_delta_space q hσ uσ s.pos.le hu'
    have h₄ := hj p p.2 le_rfl (mul_le_mul_of_nonneg_right hD₀' (Real.exp_pos _).le)
      (by rw [dist_self];positivity)
    have h₅ := mild_chosen_separation hσ uσ b hd₀ t hl' hl'' hl₀ hr hA hZ hl hu h hX hc hu' hU hd
      hD hD' h₄ (hp p hd) h₁ h₂ h₃
    exact Twin.jump_point_transfer (hm:=(rawInfo W (testing (D₀*Real.exp y) p.2)).le)
      ha hH hs hrisk hg h₅
  intro u U hu' hU hu₁ hu₂ hd hW
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mild_delta_local q hσ uσ n hχ hγ s.pos.le (Real.exp_pos y)
    ((mul_nonneg hu' (Real.exp_pos _).le).trans hU)
  have h₆ := mild_jump_compare hσ uσ b hd₀ t hl' hl'' hl₀ hr hA hZ hl hu h hX hc hu' hU hW hD hD'
    (hj p p.1 hu₁ hu₂ hd) (hp' p hu₁) (hinput p.1 hu₁) hD'' h₁ h₂ h₃ h₄ h₅ hd
  exact Twin.jump_local_transfer (hm:=(rawInfo W (testing U p.1)).le) ha hH hs hrisk hg h₆

end Board
end Gauge
end Critical.Shield.Method.Vary
end

