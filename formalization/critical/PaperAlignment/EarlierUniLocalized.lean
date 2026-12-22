import PaperAlignment.EarlierUniClean
import PaperAlignment.EarlierUniRatePhysical
import PaperAlignment.EarlierUniPairScope
import PaperAlignment.EarlierUniFarCommon

/-! Apply the full comparison at a common selected restart for every testing radius, including radii beyond the polynomial window. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniLocalizedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

variable {b₀ : EarlierDrift} {B₀ : ℝ} {K₀ K₁ K₂ K₃ : PT → ℂ}

variable {D₀ D₁ D₂ D₃ D₄ J₁ C₁ γ₀ χ : ℝ} {E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "ξ₀" => Room.focusedExponent m

def uniPairConstant (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (D G L C₀ C₁ C' : ℝ) (n : ℕ) :=
  focusJumpChange (lensRawC q hσ uσ) D (focusChange q.setup.M G L (max C₁ C') n) *
    (focusGrowth q.setup.M G L C₀ n*3)

theorem uni_pair_constant (q : Plan β) {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (hD : 0 ≤ D) (hg : 0 ≤ G) (hl : 0 ≤ L) (C₀ C₁ C' : ℝ) (n : ℕ) :
    0 ≤ uniPairConstant q hσ uσ D G L C₀ C₁ C' n := by
  have hc : 0 < lensRawC q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.1
  have hm := q.setup.nonneg
  unfold uniPairConstant focusJumpChange focusChange focusGrowth focusMultiplier focusPairMultiplier focusFactor
  positivity

theorem uni_localized {hi : i ≤ endIndex} {e : s.Shot y} {V : Input}
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A) (hσA : 1/σ+1 ≤ A)
    (hr : Regime C N θ) (hk : k < endIndex) (his : i ≤ k)
    (hl' : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1)) (hZ : 30 ≤ Z)
    (hal : Real.exp y/(n₀)^f ≤ rad i) (hau : rad i ≤ Real.exp y/(n₀)^Z)
    (hJ : 1 ≤ J₀*(n₀)^2) (hJ₁ : 1 ≤ J₁*(n₀)^2)
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hα : 0 < α)
    (hg : 0 ≤ G) (hl : 0 ≤ L) (hD : 0 ≤ D)
    (hχ : χ = uniExponent γ g.α α δ γ₀ b₀.α (lensDecay q hσ uσ) n)
    (hB : B₀ = uniPairConstant q hσ uσ D G L C₀ C₁ C' n)
    (hN : focusDivisor n ≤ A) (hcost : ((ξ₀)-21)/χ ≤ A)
    (htoll : Real.exp (-(((ξ₀)-21)*A))*uniPairMass b₀ a g B₀ A f*shortProbeConstant σ ≤ uniToll m A)
    (hU : focusDivisor n*Real.exp y ≤ U) (hb : dist p.1 p.2 ≤ U/960)
    (hp : d.RateGates e p.1 z z' U K F G L (earlierRateScale α (ξ₀) A (U/4/Real.exp y)) (ξ₀))
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) p.1 z z' U K' C₁ δ
      (C'*Real.exp (-(γ*(U/Real.exp y)))))
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (h₀' : d.room.self_of_nhds.EarlierReturnGates (obs) p.1 z z' U J₁ g.L g.κ g.γ
      (Real.exp (-(g.α*(U/2/Real.exp y)))))
    (hx : b₀.briefTest hσ d.room.self_of_nhds e.bound e.arc (U/2) p.1 z z')
    (hy : d.MildNearInputs e hσ V p.1 (U/2) (D*Real.exp (-(γ₀*(U/2/Real.exp y)))) z z')
    (hv : ∀ v, v = z ∨ v = z' → d.UniView hi e k X (hσ:=hσ) uσ a n p v δ₀ (E₁ v) (E₂ v)) :
    ∃ K K' : PT → ℂ, d.UniCleanContrast hi e z z' hσ uσ p b₀ a g f B₀ δ₀ δ
      (Real.exp (-(χ*(U/Real.exp y)))) K K' := by
  subst χ
  subst B₀
  have hξ : 22 ≤ (ξ₀) := by unfold Room.focusedExponent; linarith only [historyExponent_nonneg m]
  have hδ' := (d.lens_columns e hσ uσ hy.1 z).2.1
  obtain ⟨hR,hT,hcomp,hS,hE,hE',hd,hc,hw,hw',hγ',hold,hread⟩ :=
    uni_decay hγ g.hα hα hδ hγ₀ b₀.hα hδ' (Real.exp_pos _) hξ hN hcost hU
  have hU₀ := (mul_pos (focus_divisor_pos n) (Real.exp_pos _)).le.trans hU
  have hidx := d.shot_between hk hl' hu
  have hh := (d.level_le hk.le his hr).trans hidx.2.1
  have hsep := d.brief_scale_separation hi e hA hZ hσ hσA hau
  have hratio := d.point_ratios hi e hA hZ hal hau
  have htime := hratio.2
  rw [d.point_time] at htime
  have hb₁ : (d.site hi).S ≤ (Real.exp y)^2 := by
    rw [←d.point_time e]
    exact hsep.trans (mul_le_of_le_one_left (d.point e).positive.le (uσ.trans (by norm_num)))
  have hb' : dist p.1 p.2 ≤ U/2/240 := by linarith only [hb,hU₀]
  have hdual : d.BriefCoupledAt hi e hσ b₀ (f*2) p (U/2) z z' := by
    refine brief_coupled_report (by positivity) hy.1 (uσ.trans (by norm_num)) hh ?_ hsep hratio.2
    intro u hu₀
    have hh' v (hw : v = z ∨ v = z') := d.point_vacant hi hu hidx.2.2
      (jump_vacancy (d:=d) hk hA ((hv v hw).1 u hu₀))
    have hxu : dist p.1 u ≤ U/2/240 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu₀
      rcases hu₀ with rfl|rfl
      · rw [dist_self];positivity
      exact hb'
    exact hx hh (s.scheduled d.fit d.small hi).arc hsep u hxu
      (hh' z (.inl rfl)) (hh' z' (.inr rfl))
  obtain ⟨Y,hY⟩ := d.uni_pair_reserve hi e z hσ uσ a g δ₀ δ (ξ₀)
  obtain ⟨Y',hY'⟩ := d.uni_pair_reserve hi e z' hσ uσ a g δ₀ δ (ξ₀)
  have hc' := uni_pair_scope (X:=X) hA hn hu hJ hJ₁ hidx.2.2 hb₁ hy.1.1 hcomp hb hR le_rfl hT
    hδ.le hδ₀.le hE hd hE' hc hw hw' hg hl hp h h' h₀'
    (fun v hor => ⟨(hv v hor).1 p.2 (by simp),(hv v hor).2.1⟩) hY hY'
  have hm := q.setup.nonneg
  have hG : 1 ≤ focusGrowth q.setup.M G L C₀ n := one_le_pow₀ (le_add_of_nonneg_right
    (by unfold focusMultiplier focusFactor; positivity))
  have hK : 0 ≤ focusChange q.setup.M G L (max C₁ C') n := by
    unfold focusChange focusPairMultiplier focusFactor
    positivity
  have hr' := uni_pair_read hG ((Real.exp_pos _).le.trans hR) hS hD hK hE hE' hread hγ' hb' hy hc'
  obtain ⟨_,_,hj⟩ := uni_contrast hA (uni_pair_constant q hσ uσ hD hg hl C₀ C₁ C' n) htime hold hE' hY hY' hdual hr'
  exact uni_clean hj htoll


end Board
end Gauge
end Critical.Shield.Method.Vary
end