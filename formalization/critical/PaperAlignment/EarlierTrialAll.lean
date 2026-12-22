import PaperAlignment.EarlierTrialFocus
import PaperAlignment.EarlierTrialStart

/-! Calibrated result with nonuniform forward norm. Independent estimates for the short probe and the motion window are combined at exactly the same observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialAll0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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

theorem trial_jump_separation {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (t : d.TrueTable hk e X ν n g₀ K₂) {l : ℕ} (hl' : k ≤ l) (hl'' : l ≤ k+1) (hl₀ : l ≤ endIndex)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.TrialNearWindow e k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H₁)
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
  obtain ⟨T,hT,ht⟩ := trial_earlier_window_sum hk hl' hl'' h hX hc p h₀' hd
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
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialAll1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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

theorem trial_jump_compare {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (t : d.TrueTable hk e X ν n g₀ K₂) {l : ℕ} (hl' : k ≤ l) (hl'' : l ≤ k+1) (hl₀ : l ≤ endIndex)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.TrialNearWindow e k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H₁)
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
  obtain ⟨T,hT,ht⟩ := trial_earlier_window_difference hk hl' hl'' h hX hc p h₀' hU hW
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
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialAll2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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

theorem trial_jump_rows {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g₀ : TrueRule q}
    (t : d.TrueTable hk e X ν n g₀ K₂)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ ν)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.TrialNearWindow e k ((largePower θ (chosenPower ν) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H₁)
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
  have hH := hX.nn
  have hs := d.jumpAllowed_meas e hD hD'
  have hg := hglobal hl₀ p
  constructor
  · intro u hu' hU hd
    obtain ⟨h₁,h₂,h₃⟩ := jump_delta_space q s.pos.le hu'
    have h₄ := hj p p.2 le_rfl (mul_le_mul_of_nonneg_right hD₀' (Real.exp_pos _).le)
      (by rw [dist_self];positivity)
    have h₅ := trial_jump_separation t hl' hl'' hl₀ hr hA hZ hl hu h hX hc hu' hU hd
      hD hD' h₄ (hp p hd) h₁ h₂ h₃
    exact Twin.jump_point_transfer (hm:=(rawInfo W (testing (D₀*Real.exp y) p.2)).le)
      ha hH hs hrisk hg h₅
  intro u U hu' hU hu₁ hu₂ hd hW
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := jump_delta_local q n hχ hγ s.pos.le (Real.exp_pos y)
    ((mul_nonneg hu' (Real.exp_pos _).le).trans hU)
  have h₆ := trial_jump_compare t hl' hl'' hl₀ hr hA hZ hl hu h hX hc hu' hU hW hD hD'
    (hj p p.1 hu₁ hu₂ hd) (hp' p hu₁) (hinput p.1 hu₁) hD'' h₁ h₂ h₃ h₄ h₅ hd
  exact Twin.jump_local_transfer (hm:=(rawInfo W (testing U p.1)).le) ha hH hs hrisk hg h₆

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialAll3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
set_option maxHeartbeats 8500000

theorem trial_ready_jump_observations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 0 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ γ D V L : ℝ) (a c g : EarlierDrift),
        2 ≤ D₀ ∧ 0 < χ ∧ 0 < γ ∧ 0 < D ∧ 0 ≤ L ∧
        ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ, ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
        ∀ K₂ Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ g₀ : TrueRule q, ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            let Z₀ := jumpAmount n V (focusedPolynomial a c A n f * d.paperMajor X H k)
              (d.paperMajor X H k)
            d.JumpRows e X k n f g₀ g H κ η K₀ K₂ Z₀ D L χ γ D₀ := by
  let H₀ := 256*(b₀+62)
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  filter_upwards [trial_earlier_focused_conclusion W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hm₀ : H₀ = 256*(historyExponent m+62) := by simp only [H₀,hprice]
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨a,c,G,L,C₀,C₁,_,_,_,_,hp⟩ := hp q m hs family hh hδ
  obtain ⟨D₂,D,γ,g,hD₂,hD,hγ,hinput⟩ := jump_inputs W φ m B family.profiles hβ
  filter_upwards [hp,jump_reserve_history family hh hb hδ hβ hT hcover,
    hs.trial_earlier_supp_motions hsc hb family hT hh hδ hβ hgauge hK hK'] with R hp hb₀ hm
  filter_upwards [hp,hb₀,hm] with J hp hb₀ hm
  obtain ⟨n,D₁,χ,_,hχ,hp⟩ := hp
  let D₀ := max D₁ D₂
  have hD₀ : 2 ≤ D₀ := hD₂.trans (le_max_right _ _)
  let V := focusGrowth q.setup.M G L C₀ n
  let L' := ‖focusChange q.setup.M G L C₁ n‖
  refine ⟨n,D₀,χ,γ,D,V,L',a,c,g,hD₀,hχ,hγ,hD,norm_nonneg _,?_⟩
  intro θ hθ M
  obtain ⟨κ,η,hκ,hη,hη',hm⟩ := hm hθ M
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro K₂ Z hZ f
  obtain ⟨g₀,hg₀⟩ := true_table W φ m B M K₂ θ Z n hZ
  refine ⟨g₀,?_⟩
  filter_upwards [hp θ M Z hZ,hb₀,hm,hinput,hg₀,
    trial_jump_mist_physical W φ m hh B M θ Z n,trial_jump_global_moments W φ m B hh,
    trial_earlier_drift_physical W φ m family hh B M K₂ θ Z n g hZ,
    trial_earlier_panel_physical W φ m family hh B M K₂ θ Z n g₀ hZ,
    reserve_even (by decide : 0 < 128) W φ m B hh,eventually_ge_atTop (10:ℝ),eventually_ge_atTop D₀]
    with N hp hb₀ hm hinput hg₀ hmist hglobal hloc hsep hres hN hN'
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX Z₀
  obtain ⟨D₃,D₄,hD₃,hP₃,hD₄,hP₄,hp⟩ := hp d hr hx hrun
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  obtain ⟨_,⟨t⟩⟩ := hg₀ d hk hr (hres d hw hv) hl hu hcut X
  have hA := hN.trans d.fit.low
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hex := d.earlier_shot_horizon e hβ hk hl hu
  have hh₀ := hm.2 d hr hplate hpos hsize hrun e hex.1 hex.2.1
  have hwin : d.TrialNearWindow e k (f+2) κ η K₀ := d.trial_earlier_near_window e hr hk hl
    (by linarith only [hN]) hh₀
  have h₀' : 0 ≤ D₀ := by linarith only [hD₀]
  have h₁ : D₀ ≤ A^2 := (hN'.trans d.fit.low).trans
    (le_self_pow₀ (by linarith only [hA]) (by decide))
  have h₂ {U : ℝ} (hU : D₀*Real.exp y ≤ U) :=
    (mul_le_mul_of_nonneg_right (show D₂ ≤ D₀ from le_max_right _ _) (Real.exp_pos _).le).trans hU
  intro l hl' hl'' hl₀ p₀
  refine trial_jump_rows (e:=e) t hr hA hZ hl hu hwin hX
    (fun j => (candidate_range d.fit hr hk hA hl hu hcut j).1) hD₃ hD₄
    (hb₀ d hx hrun hfilter e (by rw [←hm₀];exact hP₃) hP₄) (fun {l} hl p => hglobal d hw hv X hX hl e p)
    h₀' h₁ hχ hγ hD.le ?_ (hsep d hk hr (neg_neg A) hx hl hu hcut X e t hX)
    ?_ (fun x {U} hU => hinput d hr hx hk y hl hu e t.slender x (h₂ hU)) hl' hl'' hl₀ p₀
  · intro p b U hU hU' hdist
    have hu₀ := (mul_nonneg h₀' (Real.exp_pos _).le).trans hU
    have hd := (mul_le_mul_of_nonneg_right
      (show D₁ ≤ D₀ from le_max_left _ _) (Real.exp_pos _).le).trans hU
    exact jump_collect t.slender hu₀ hU' (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))
      (hmist d hk hr hx hl hu X e hX) (hp hk y hl hu hcut e X hX b hd hU' p p.2 (by simp) hdist)
  intro p U hU
  have hu₂ : Real.exp y ≤ U/2 := by
    linarith only [mul_le_mul_of_nonneg_right hD₀ (Real.exp_pos y).le,hU]
  exact hloc d hk hr hplate (neg_neg A) hx hl hu hcut X e t hX p hu₂
    (by linarith only [hu₂,Real.exp_pos y])

theorem trial_ready_jump_initial_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ (M : ℝ) (F : ℕ),
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  let H₀ := 256*(b₀+62)
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  filter_upwards [earlier_physical_probes W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hm₀ : H₀ = 256*(historyExponent m+62) := by simp only [H₀,hprice]
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨L₀,c,D₀,G,L,α,_,hD₀,_,_,_,hp⟩ := hp q m hs hsc family hT hh hδ hgauge
  filter_upwards [hp K₀ (by linarith only [hK]) hK',
    hs.trial_earlier_supp_motions hsc hb family hT hh hδ hβ hgauge (by linarith only [hK]) hK',
    trial_jump_far_rows family hh hb hδ hβ hcover hK',
    jump_reserve_history family hh hb hδ hβ hT hcover] with R hp hm hf hb₀
  filter_upwards [hp,hm,hf,hb₀] with J hp hm hf hb₀
  obtain ⟨a₀,n,r,_,l,D₁,J₁,F₁,δ,hD₁,_,_,hδ',hp⟩ := hp
  obtain ⟨δ₀,γ₀,hδ₀,hγ₀,hf⟩ := hf
  obtain ⟨r',hstart⟩ := trial_earlier_start_prepared W φ m hb family.profiles a₀
  intro θ hθ M F
  let Z := (F:ℝ)+30
  have hZ : 30 ≤ Z := by unfold Z; linarith only [Nat.cast_nonneg (α:=ℝ) F]
  let f := largePower θ (chosenPower Z) (2*n)
  have hF : F ≤ f+2 := by
    have hu : (F:ℝ) < (f:ℝ) := lt_of_le_of_lt (by unfold Z;linarith : (F:ℝ) ≤ Z)
      (large_exponent _ _ _)
    have hF' : F < f := by exact_mod_cast hu
    omega
  obtain ⟨_,_,_,_,_,hp⟩ := hp hθ M
  obtain ⟨κ,η,_,hη,_,hm⟩ := hm hθ M
  obtain ⟨_,hp⟩ := hp K₀ Z hZ
  obtain ⟨E,hE,hf⟩ := hf M
  obtain ⟨ρ,τ,hρ,hρ₁,hρ₂,hρ₃,hρ₄,hτ,hτ₁,hτ₂,hτ₃⟩ :=
    jump_base_pace a₀ n hη hδ' hE hδ₀ hγ₀
  obtain ⟨a,hpoly⟩ := jump_base_poly φ m a₀ θ κ η τ D₁ J₁ F₁ f r' l
  have h₀' : 1 ≤ earlierDilation n*240 := by
    unfold earlierDilation
    linarith only [show (1:ℝ) ≤ 1200^(2*n) from one_le_pow₀ (by norm_num)]
  refine ⟨a,τ,hτ,?_⟩
  filter_upwards [hp 128 (by decide),hm,hstart 128 (by decide),hf,hb₀,hpoly,trial_jump_global_moments W φ m B hh,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop E,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hm hstart hf hb₀ hpoly hg hN he hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have ha := hN.trans d.fit.low
  have hA : 1 ≤ A := by linarith only [ha]
  have hH := hX.nn
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  have hA₀ : 1 ≤ (⌊A⌋₊:ℝ) := by
    linarith only [ha,Nat.lt_floor_add_one A]
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA₀ hF) (d.fit.pos (Nat.zero_le _)).le)
  obtain ⟨D,E₀,Y,F',hm₁,hp₁,hm₂,hp₂,_,hw⟩ := hp.2 d hr hx hrun
  obtain ⟨e',hread⟩ := hw hk y hl hu
  obtain ⟨hb₁,_,hc₁⟩ := hread.2.2.1 hcut'
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hex := d.earlier_shot_horizon e hβ hk hl hu
  have hwin : d.TrialNearWindow e k (f+2) κ η K₀ := d.trial_earlier_near_window e hr hk hl
    (by linarith only [hN]) (hm.2 d hr hplate hpos hsize hrun e hex.1 hex.2.1)
  have hb' := d.trial_earlier_start_rows e a₀ hk hl hcut' hwin r'
    (hstart d (neg_neg A) hx (f+2) hk y e hl hu hcut')
  have hw₀ : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  let i := (f+2)*2+4
  let S := earlierFirstTariff q A J₁ F₁ i (i*l)
  have hc : ∀ {U : ℝ}, D₁*Real.exp y ≤ U → U ≤ A^3*Real.exp y →
      d.TrialEarlierFirstRows e D E₀ a₀ k (f+2) r' κ η K₀ U (U/earlierDilation n) δ S := by
    intro U hU hU'
    have hU₀ := (mul_nonneg (by linarith only [hD₁,hD₀] : 0 ≤ D₁) (Real.exp_pos _).le).trans hU
    exact trial_earlier_first_rows (fun b => hc₁ b hU hU') hb₁ hb' hwin hcut'
      (by unfold earlierDilation; positivity)
  let T := jumpBaseFactor φ m a₀ N θ A κ η S f r'
  have hh₀ : d.JumpInner e X k H E D₁ ρ T (earlierDilation n*240) := by
    intro l hj hl₀
    exact trial_jump_base_rows (d:=d) (e:=e) (κ:=κ) (η:=η) (a₀:=a₀) (g₁:=r') (f:=f) (S:=S) (n:=n) hk hX hl hcut' hQ
      hK hρ hρ₁ hρ₂ hρ₃ hρ₄ (he.trans d.fit.low) hA hb' hc hm₂ hm₁
      (hb₀ d hx hrun hfilter e (by rw [←hm₀];exact hp₂) hp₁)
      (fun {l} hl p => hg d hw₀ hv X hX hl e p) hj hl₀
  have hh₁ : d.JumpRange e X k H K₀ τ (2*T*Real.exp (τ*D₁)) := by
    intro l hj hj'
    exact jump_window_join (e:=e) hk.le hH (show 2 ≤ T from le_max_left _ _) h₀'
      (by linarith only [hD₀,hD₁] : 2 ≤ D₁) hτ hτ₁ hτ₂ hτ₃ hh₀
      (hf d hr hx hrun hk y hl hu e X hX) hj hj'
  have h₁ : 2*T*Real.exp (τ*D₁) ≤ A^a :=
    ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hpoly A d.fit.low)
  have h₂ : d.JumpRange e X k H K₀ τ (A^a) := by
    intro l hj hj'
    exact jump_range_grow (e:=e) ((mul_nonneg (Real.exp_pos _).le hH).trans hQ) hh₁ h₁ hj hj'
  exact ⟨jump_range_geometry (e:=e) hk.le hr hl hp.1 h₂,
    jump_range_rare (e:=e) (by linarith only [ha]) hK hH hQ h₂⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialAll4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
set_option maxHeartbeats 8500000

theorem trial_ready_jump_rows_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ γ D V L : ℝ) (a c g : EarlierDrift),
        2 ≤ D₀ ∧ 0 < χ ∧ 0 < γ ∧ 0 < D ∧ 0 ≤ L ∧
        ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ, ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
        ∀ Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ (g₀ : TrueRule q) (ρ τ : ℝ), 0 < ρ ∧ 0 < τ ∧ ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            let T := jumpShortFactor φ m g₀ g N θ A κ η ρ (jumpFactor a c A n f V) D L n f
            d.JumpRange e X k H K₀ τ (2*T*Real.exp (τ*D₀)) := by
  filter_upwards [trial_ready_jump_observations W φ b₀ hb₀' hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hK₁ : 0 ≤ K₀ := by linarith only [hK]
  filter_upwards [hp m hprice hs hcover hsc family hh hδ hgauge K₀ hK₁ hK',
    trial_jump_far_rows family hh hb hδ hβ hcover hK'] with R hp hf
  filter_upwards [hp,hf] with J hp hf
  obtain ⟨n,D₀,χ,γ,D,V,L,a,c,g,hD₀,hχ,hγ,hD,hL,hp⟩ := hp
  obtain ⟨δ,γ₀,hδ',hγ₀,hf⟩ := hf
  refine ⟨n,D₀,χ,γ,D,V,L,a,c,g,hD₀,hχ,hγ,hD,hL,?_⟩
  intro θ hθ M
  obtain ⟨E,hE,hf⟩ := hf M
  obtain ⟨κ,η,hκ,hη,hη',hp⟩ := hp hθ M
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro Z hZ f
  obtain ⟨g₀,hp⟩ := hp K₀ Z hZ
  obtain ⟨ρ,hρ⟩ := jump_pace g₀ g n hη hχ hγ (by linarith only [hE] : 0 < E)
  have hp₀ := hρ.pos
  let τ := min (ρ/960) (min δ γ₀)
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨g₀,ρ,τ,hp₀,ht,?_⟩
  filter_upwards [hp,hf,eventually_ge_atTop E,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hf hN hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have hh₁ : d.JumpRows e X k n f g₀ g H κ η K₀ K₀
      (jumpFactor a c A n f V*d.paperMajor X H k) D L χ γ D₀ := by
    rw [←jump_factor_mul]
    intro l hj hj'
    exact hp d hr hx hrun hfilter hk y hl hu hcut e X hX hj hj'
  have hH := hX.nn
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  intro T l hj hj'
  exact jump_ranges (e:=e) hk.le hH hQ hK hρ (jump_factor_nn a c V n f s.pos.le) hE
    (hN.trans d.fit.low) hD₀ ht (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hh₁ (hf d hr hx hrun hk y hl hu e X hX) hj hj'

theorem trial_ready_jump_support_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ,
        ∀ {θ : ℝ}, 0 < θ → ∀ M Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  filter_upwards [trial_ready_jump_rows_physical W φ b₀ hb₀' hβ] with B hp
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hp m hprice hs hcover hsc family hh hδ hgauge K₀ hK hK'] with R hp
  filter_upwards [hp] with J hp
  obtain ⟨n,D₀,χ,γ,D,V,L,a,c,g,_,_,_,_,_,hp⟩ := hp
  refine ⟨n,?_⟩
  intro θ hθ M Z hZ f
  obtain ⟨κ,η,_,_,_,hp⟩ := hp hθ M
  obtain ⟨g₀,ρ,τ,_,ht,hp⟩ := hp Z hZ
  obtain ⟨d₀,hd⟩ := jump_rows_polynomial φ m g₀ a c g θ κ η ρ τ V D L D₀ n f
  refine ⟨d₀,τ,ht,?_⟩
  filter_upwards [hp,hd,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop (4*(16*|M|+2))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hd hN hw hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have hH := hX.nn
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  have h₀' := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have h₁ := ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hd A d.fit.low)
  have he : d.JumpRange e X k H K₀ τ (A^d₀) := by
    intro l hj hj'
    exact jump_range_grow (e:=e) h₀'
      (hp d hr hx hrun hfilter hk y hl hu hcut e X hX) h₁ hj hj'
  exact ⟨jump_range_geometry (e:=e) hk.le hr hl hw he,
    jump_range_rare (e:=e) (hN.trans d.fit.low) hK hH hQ he⟩

theorem trial_ready_jump_every_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H := by
  filter_upwards [trial_ready_jump_initial_physical W φ b₀ hb₀' hβ,trial_ready_jump_support_physical W φ b₀ hb₀' hβ] with B hs hl
  intro q m hprice K u hsetup hcover hsc family hh hδ hgauge K₀ hK hK'
  filter_upwards [hs m hprice hsetup hcover hsc family hh hδ hgauge K₀ hK hK',
    hl m hprice hsetup hcover hsc family hh hδ hgauge K₀ hK hK'] with R hs hl
  filter_upwards [hs,hl] with J hs hl
  obtain ⟨n,hl⟩ := hl
  intro θ hθ M
  let f := largePower θ (chosenPower 30) (2*n) + 2
  obtain ⟨b,γ,hγ,hl⟩ := hl hθ M 30 le_rfl
  obtain ⟨a,τ,hτ,hs⟩ := hs hθ M f
  refine ⟨max a b,min τ γ,lt_min hτ hγ,?_⟩
  filter_upwards [hs,hl] with N hs hl
  intro A C x₀ s d hr hx hrun hfilter k hk y h₁ h₂ e X H hX
  have hA := d.fit.positive.le.trans d.fit.low
  have hQ := (d.charge_nn hk.le X).trans
    (d.charge_le_paperMajor hk.le X (hX.nn))
  rcases le_total (Real.exp y) ((⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0) with hcut | hcut
  · exact jump_enlarge (e:=e) hA hQ (le_max_left a b) (min_le_left τ γ)
      (hs d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)
  exact jump_enlarge (e:=e) hA hQ (le_max_right a b) (min_le_right τ γ)
    (hl d hr hx hrun hfilter hk y h₁ h₂ hcut e X hX)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialAll5Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
open scoped ProbabilityTheory

variable [HeatRatio]
set_option maxHeartbeats 8500000

/-- At fixed input accuracy K₀ this uses the actual calibrated candidates, with
    no assumed clipping or screening estimates. The rare bound uses 64, the
    point and locality bounds and the reference charge use 128. -/
theorem T_supp_scaled_orders (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H ∧ d.JumpSuppression e X k v o H ∧ d.JumpSuppressionRatio e X k v o H := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hK' : 0 < K₀+2 := by linarith only [hK]
  have hlow : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/(K₀+2) :=
    nhdsWithin_le_nhds (ge_mem_nhds (by positivity : 0 < 1/(K₀+2)))
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num),hlow] with β p hβ
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,
    trial_ready_jump_every_window W φ (historyExponent (p.base φ)) (historyExponent_nonneg _) p.tiny,
    eventually_gt_atTop (0:ℝ)] with B hs hr hg hp hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨n,⟨hc,_⟩,hr⟩ := ((Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).and (hr l)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  have he := hp m (p.candidate_history φ W B l n) (hs l n) hr hc.screens family hh hδ hM K₀ hK
    (jump_history_fit m hK hδ hβ)
  refine ⟨q,m,hM,?_⟩
  filter_upwards [he,jump_trigger_estimate W φ m family hh hb hδ p.tiny,
    jump_trigger_ratio_estimate W φ m family hh hb hδ p.tiny] with R he ht hu
  filter_upwards [he,ht,hu] with J he ht hu
  intro θ hθ M
  obtain ⟨a,τ,ht',he⟩ := he hθ M
  refine ⟨a,τ,ht',?_⟩
  intro v o
  filter_upwards [he,ht (a+1+v+o),hu (a+1+v+o)] with N he ht hu
  intro A C x₀ s d hreg hx hrun hfilter k hk y h₁ h₂ e X H hX
  obtain ⟨h₃,h₄⟩ := he d hreg hx hrun hfilter hk y h₁ h₂ e X hX
  refine ⟨h₃,h₄,?_,?_⟩
  · intro l hj hj' hl₀ p V ι I S hI he
    exact (h₄ hj hj' hl₀ p).2 v o I S hI (fun i hi => ht d hreg hx hrun hk y h₁ h₂ e (he i hi))
  intro l hj hj' hl₀ p V ι I S hI he
  exact (h₄ hj hj' hl₀ p).2 v o I S hI (fun i hi => hu d hreg hx hrun hk y h₁ h₂ e (he i hi))

#print axioms T_supp_scaled_orders

end Board
end Gauge
end Critical.Shield.Method.Vary
end