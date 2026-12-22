import PaperAlignment.EarlierUniMatched
import PaperAlignment.EarlierUniRaw

/-! Physical event for the paired, signed full earlier representation. The same chosen boundary supports the separated and comparison estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniTwinsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {rule : BriefRule q hσ} {P₀ : ℝ} {Y₆ : (ℕ → Ω) → ℝ}
local notation "Duo" => (PT → ℂ) × (PT → ℂ)

variable {D₅ : ℝ} {Λ Λ' Λ'' : Set (ℕ → Ω)}

def UniTwins (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n : ℕ) (Z P B δ₀ δ χ D₅ : ℝ) (Λ Λ' Λ'' : Set (ℕ → Ω))
    (E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ : (ℕ → Ω) → ℝ) :=
  ∀ (p : PT) {U : ℝ}, D₅*Real.exp y ≤ U → dist p.1 p.2 ≤ U/960 →
    ∀ᵐ z ∂twins W (testing U p.1), z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ Λ → z.2 ∉ Λ → z.1 ∉ Λ' → z.2 ∉ Λ' → z.1 ∉ Λ'' → z.2 ∉ Λ'' →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniPaired hi e X z.1 z.2 hσ uσ p rule b₀ a g n f P B δ₀ δ
          (Real.exp (-(χ*(U/Real.exp y)))) E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆

theorem uni_twins {hk : k < endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A) (hσA : 1/σ+1 ≤ A)
    (hr : Regime C N θ) (hl' : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1)) (hZ : 30 ≤ Z)
    (hJ : 1 ≤ J₀*(n₀)^2) (hJ₁ : 1 ≤ J₁*(n₀)^2)
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hα : 0 < α)
    (hg : 0 ≤ G) (hl : 0 ≤ L) (hD : 0 ≤ D)
    (hχ : χ = uniExponent γ g.α α δ γ₀ b₀.α (lensDecay q hσ uσ) n)
    (hB : B₀ = uniPairConstant q hσ uσ D G L C₀ C₁ C' n)
    (hN : focusDivisor n ≤ A) (hcost : ((ξ₀)-21)/χ ≤ A)
    (htoll : Real.exp (-(((ξ₀)-21)*A))*uniPairMass b₀ a g B₀ A (dep)*shortProbeConstant σ ≤ uniToll m A)
    (hs : d.good ⊆ d.room.self_of_nhds.safe (ind (endIndex)))
    (hraw : d.UniRaw e hσ b₀ g D₀ J₁ K' C₁ C' D δ γ γ₀)
    (hw : d.UniWindow e Λ'' D₁ G L α K F)
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (hsel : d.UniFarCommon hk e X uσ rule a n Z δ₀ P₀ Λ Λ' E₀ E₁ E₂ Y₀ Y₃ Y₄)
    (hf : ∀ᵐ v ∂ν₀, v ∈ d.room.self_of_nhds.safe (obs) →
        ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        d.BriefWarmReserve hi X y g (δ/2) (ξ₀) v (E₃ v))
    (hv : ∀ᵐ v ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        d.uniOldLoss hi e b₀ X v ≤ Y₅ v)
    (ht : ∀ᵐ v ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        uniToll m A*((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₆ v) :
    d.UniTwins hk e X hσ uσ rule b₀ a g n Z P₀ B₀ δ₀ δ χ
      (max (focusDivisor n) (max D₀ D₁)) Λ Λ' Λ'' E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ := by
  obtain ⟨P₁,hP,hsample⟩ := hsel
  have hh := hP.and (hf.and (hv.and ht))
  have hs₀ := Shot.later_safe d.room.self_of_nhds ((d.shot_between hk hl' hu).2.2.trans (d.level_le le_rfl hk hr))
  intro p U hU hdist
  have hR := Real.exp_pos y
  have hU₀ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le).trans hU
  have hU₁ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le).trans hU
  have hU₂ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le).trans hU₁
  have hU₃ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le).trans hU₁
  let hinfo := (OffBall.rawInfo W (testing U p.1)).le
  filter_upwards [(Twin.first ν₀ hinfo).quasiMeasurePreserving.ae hh,
    (Twin.second ν₀ hinfo).quasiMeasurePreserving.ae hh, hraw p.1 hU₂,hw p.1 hU₃]
      with z h₁ h₂ h₃ h₄ hz hz' hd hd' hw₁ hw₂ hy₁ hy₂
  obtain ⟨j,hal,hau,hview⟩ := hsample z.1 z.2 h₁.1 h₂.1 hz hz' hd hd' hw₁ hw₂ p
  let i := candidate θ (chosenPower Z) k j
  have hi : i ≤ k := candidate_le _
  have hs₁ := hs₀ (hs hz)
  have hs₂ := hs₀ (hs hz')
  obtain ⟨hp,hy,hx,hb⟩ := h₃
  have hpair := uni_localized (hi:=hi.trans hk.le) (E₁:=E₁) (E₂:=E₂) (X:=X)
    (p:=p) (d:=d) (e:=e) (g:=g) (a:=a) (b₀:=b₀) (z:=z.1) (z':=z.2) (U:=U)
    (f:=dep) (F:=F) (K:=K) (hσ:=hσ) (uσ:=uσ)
    hA hn hσA hr hk hi hl' hu hZ hal hau hJ hJ₁ hδ hδ₀ hγ hγ₀ hα hg hl hD
    hχ hB hN hcost htoll hU₀ hdist (h₄ hy₁ hy₂ hs₁ hs₂) hp h' hy hx (hb hs₁ hs₂)
      (fun v hor => (hview v hor).2)
  refine ⟨j,hal,hau,uni_paired hpair hview ?_⟩
  intro v hor
  rcases hor with rfl|rfl
  · exact ⟨h₁.2.1 hs₁ j,h₁.2.2.1 j,h₁.2.2.2 j⟩
  exact ⟨h₂.2.1 hs₂ j,h₂.2.2.1 j,h₂.2.2.2 j⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end