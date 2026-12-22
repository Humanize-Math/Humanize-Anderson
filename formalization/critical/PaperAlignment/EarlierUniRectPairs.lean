import PaperAlignment.EarlierUniRectBounds
import PaperAlignment.EarlierUniClipPhysical

/-! One full marginal event works for every endpoint pair and every admissible comparison radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectPairsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "rectSamples" => (SProd.sprod (ae ν₀) (ae ν₀))

def RectTwins (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n : ℕ) (Z P B δ₀ δ χ D₅ : ℝ) (Λ Λ' Λ'' : Set (ℕ → Ω))
    (E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ : (ℕ → Ω) → ℝ) :=
  ∀ᶠ z in rectSamples, ∀ (p : PT) {U : ℝ}, D₅*Real.exp y ≤ U → dist p.1 p.2 ≤ U/960 →
    rawRead W (testing (2*U) p.1) z.1 = rawRead W (testing (2*U) p.1) z.2 →
    z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ Λ → z.2 ∉ Λ → z.1 ∉ Λ' → z.2 ∉ Λ' → z.1 ∉ Λ'' → z.2 ∉ Λ'' →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniPaired hi e X z.1 z.2 hσ uσ p rule b₀ a g n f P B δ₀ δ
          (Real.exp (-(χ*(U/Real.exp y)))) E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆

theorem rect_twins {hk : k < endIndex} {e : s.Shot y}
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
    (hraw : d.PinnedRaw e hσ b₀ g D₀ J₁ K' C₁ C' D δ γ γ₀)
    (hw : d.PinnedWindow e Λ'' D₁ G L α K F)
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
    d.RectTwins hk e X hσ uσ rule b₀ a g n Z P₀ B₀ δ₀ δ χ
      (max (focusDivisor n) (max D₀ D₁)) Λ Λ' Λ'' E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆ := by
  obtain ⟨P₁,hP,hsample⟩ := hsel
  have hh := hP.and (hf.and (hv.and ht))
  have hs₀ := Shot.later_safe d.room.self_of_nhds ((d.shot_between hk hl' hu).2.2.trans (d.level_le le_rfl hk hr))
  filter_upwards [tendsto_fst.eventually hh,tendsto_snd.eventually hh,
    rect_raw hγ hγ₀ hD hraw,rect_window hα hl hw]
    with z h₁ h₂ hraw' hw' p U hU hdist he hz hz' hd hd' hw₁ hw₂ hy₁ hy₂
  have hR := Real.exp_pos y
  have hU₀ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le).trans hU
  have hU₁ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le).trans hU
  have hU₂ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le).trans hU₁
  have hU₃ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le).trans hU₁
  have hu₀ := (mul_pos (focus_divisor_pos n) hR).trans_le hU₀
  have h₃ := hraw' p.1 U hu₀ hU₂ he
  have h₄ := hw' p.1 U hu₀ hU₃ he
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

variable {c₀ : ℕ} {err : (ℕ → Ω) → ℝ}
def RectClipTwins (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n c : ℕ) (Z P B δ₀ δ χ D₅ : ℝ) (Λ Λ' Λ'' : Set (ℕ → Ω))
    (err : (ℕ → Ω) → ℝ) :=
  ∀ᶠ z in rectSamples, ∀ (p : PT) {U : ℝ}, D₅*Real.exp y ≤ U → dist p.1 p.2 ≤ U/960 →
    rawRead W (testing (2*U) p.1) z.1 = rawRead W (testing (2*U) p.1) z.2 →
    z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ Λ → z.2 ∉ Λ → z.1 ∉ Λ' → z.2 ∉ Λ' → z.1 ∉ Λ'' → z.2 ∉ Λ'' →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniVisible hi e X z.1 uσ p rule a n f c δ₀ P (err z.1) ∧
        d.UniVisible hi e X z.2 uσ p rule a n f c δ₀ P (err z.2) ∧
        d.UniRecordPair hi e X z.1 z.2 hσ uσ p b₀ a g f c B δ₀ δ
          (Real.exp (-(χ*(U/Real.exp y)))) err

theorem rect_clip_twins {hk : k < endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hZ : 30 ≤ Z) (hB : 0 ≤ B₀)
    (hp : UniPolynomial rule b₀ a g uσ P₀ B₀ A (dep) j c₀)
    (h : UniClipData m b₀ a g B₀ σ A (dep))
    (hx : d.RectTwins hk e X hσ uσ rule b₀ a g n Z P₀ B₀ δ₀ δ χ D₅
      Λ Λ' Λ'' E₀ E₁ E₂ E₃ Y₀ Y₃ Y₄ Y₅ Y₆)
    (hw : d.UniBoundaryCost hk X n Z Y₆)
    (he : ∀ v, Y₄ v+Y₀ v+(2*(briefGain q hσ uσ*(P₀*E₁ v+E₂ v)) + 2*(briefGain q hσ uσ*P₀)*Y₃ v) ≤ err v)
    (he' : ∀ v, uniPairError B₀ (E₁ v) (E₂ v) (E₃ v) (Y₅ v) + Y₆ v + Y₆ v ≤ err v) :
    d.RectClipTwins hk e X hσ uσ rule b₀ a g n c₀ Z P₀ B₀ δ₀ δ χ D₅ Λ Λ' Λ'' err := by
  filter_upwards [hx,tendsto_fst.eventually hw,tendsto_snd.eventually hw]
    with z hf h₁ h₂ p U hU hdist heq hz hz' hd hd' hw₁ hw₂ hy₁ hy₂
  obtain ⟨a₀,hal,hau,hg⟩ := hf p hU hdist heq hz hz' hd hd' hw₁ hw₂ hy₁ hy₂
  let i := candidate θ (chosenPower Z) k a₀
  have hi : i ≤ endIndex := (candidate_le _).trans hk.le
  have hr := (d.point_ratios hi e hA hZ hal hau).2
  rw [d.point_time] at hr
  exact ⟨a₀,hal,hau,uni_visible hp hg.2.1.1 (he _),uni_visible hp hg.2.2.1 (he _),
    uni_record_pair hA hB hr h hp hg (h₁ a₀) (h₂ a₀) he'⟩

theorem rect_clip_physical_restarts {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup) {K u : ℝ},
      SensorSetup W φ m B K u → Alarm.Family m → 103 < m.H → q.δ ≤ β → 2*K₂ ≤ historyExponent m →
      ∃ (a : EarlierDrift) (G L C₀ δ₀ : ℝ), 1 ≤ G ∧ 1 ≤ L ∧ 0 < C₀ ∧ 0 < δ₀ ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ θ M Z : ℝ, 30 ≤ Z →
      ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (g : BriefRule q hσ),
      ∃ (b₀ g₁ : EarlierDrift) (δ χ B₀ D₅ : ℝ), 0 < δ ∧ 0 < χ ∧ 0 ≤ B₀ ∧ 1 ≤ D₅ ∧
      let f := largePower θ (chosenPower Z) (2*n)
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        d.good ⊆ d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
        ∃ D D' D'' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H₀*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          MeasurableSet D'' ∧ (ν₀).real D'' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∃ e : s.Shot y, ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            ∃ E₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄ : (ℕ → Ω) → ℝ,
              Bound ν₀ ρ E₀ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ E₁ (Real.exp (-K₂*A)*H) ∧
              Bound ν₀ ρ E₂ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ Y₀ (Real.exp (-K₂*A)*H) ∧
              Bound ν₀ ρ Y₁ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ Y₂ (Real.exp (-K₂*A)*H) ∧
              Bound ν₀ ρ E₃ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ Y₃ (Real.exp (-K₂*A)*H) ∧
              Bound ν₀ ρ Y₄ (Real.exp (-K₂*A)*H) ∧
              d.UniBoundaryCost hk X n Z Y₄ ∧
              d.UniFarCommon hk e X uσ g a n Z δ₀ (focusGrowth q.setup.M G L C₀ n) D D' E₀ E₁ E₂ Y₀ Y₁ Y₂ ∧
              d.PinnedTwins hk e X hσ uσ g b₀ a g₁ n Z (focusGrowth q.setup.M G L C₀ n) B₀ δ₀ δ χ D₅
                D D' D'' E₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄ ∧
              d.RectTwins hk e X hσ uσ g b₀ a g₁ n Z (focusGrowth q.setup.M G L C₀ n) B₀ δ₀ δ χ D₅
                D D' D'' E₀ E₁ E₂ E₃ Y₀ Y₁ Y₂ Y₃ Y₄ := by
  have hρ₀ : 0 < ρ := Nat.pos_of_ne_zero hρ
  have hρ₁ : 2*ρ ≠ 0 := by omega
  have hρ₂ : ρ ≤ 2*ρ := by omega
  filter_upwards [sample_history W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hsel hb
  intro q m K u hs family hh hd hK
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨J₀,C₀,δ₀,L₀,κ₀,γ₀,hJ₀,hC₀,hδ₀,hL₀,hκ₀,hγ₀,ht⟩ :=
    Room.brief_score_bulk W φ m B family
  let a : EarlierDrift := ⟨L₀,κ₀,γ₀,1,hL₀,hκ₀,hγ₀,zero_lt_one⟩
  obtain ⟨G,L,hG,hL,hp⟩ := hs.brief_rate_diagonal hb family hT hh hd hβ
  obtain ⟨D₁,G₁,L₁,α,hD₁,hG₁,hL₁,hα,hp₁⟩ := hs.pinned_rate_physical hb family hT hh hd hβ
  refine ⟨a,G,L,C₀,δ₀,hG,hL,hC₀,hδ₀,?_⟩
  filter_upwards [hp,hp₁,eventually_gt_atTop (0:ℝ)] with R hp hp₁ hR
  filter_upwards [hp,hp₁] with J hp hp₁
  obtain ⟨n,hc⟩ := hsel q m family hh hd (11*R) (2*J)
  refine ⟨n,?_⟩
  intro θ M Z hZ σ hσ uσ g
  obtain ⟨b₀,g₁,D₀,J₁,K',C₁,C',D₄,δ,γ,γ₁,hD₀,hJ₁,hD₄,hδ,hγ,hγ₁,hraw⟩ :=
    pinned_raw hσ uσ W φ m B family hβ
  let χ := uniExponent γ g₁.α α δ γ₁ b₀.α (lensDecay q hσ uσ) n
  let B₀ := uniPairConstant q hσ uσ D₄ G₁ L₁ C₀ C₁ C' n
  let D₅ := max (focusDivisor n) (max D₀ D₁)
  have hχ : 0 < χ := uni_exponent_pos hγ g₁.hα hα hδ hγ₁ b₀.hα
    (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1 _
  have hB₀ : 0 ≤ B₀ := uni_pair_constant q hσ uσ hD₄.le
    (zero_le_one.trans hG₁) (zero_le_one.trans hL₁) _ _ _ _
  have hD₅ : 1 ≤ D₅ := (hD₀.trans (le_max_left _ _)).trans (le_max_right _ _)
  refine ⟨b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,?_⟩
  intro f
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hc (historyDepth θ (chosenPower Z) (2*n))).and
    (ht.and (hraw.and (uni_toll_mass m b₀ a g₁ B₀ σ f))))
  let a' : EarlierDrift := ⟨g.L,g.κ,g.γ,1,g.hL,g.hκ,g.hγ,zero_lt_one⟩
  have hprice₀ := brief_local_costs hρ₁ W φ m B M K₂ θ Z n g.hκ
    ((stripPulse g.hκ*g.L)^2) (sq_nonneg _) (f*2*7+6) σ
  have hprice₁ := brief_local_costs hρ₁ W φ m B M K₂ θ Z n a.hκ
    (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) (strip_warm_factor_nn _ _ (Real.exp_pos _).le) (f*2*9+42) σ
  have hprice₂ := brief_dual_order hρ₁ W φ m B M K₂ θ Z n hZ a'
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hp₁.and ((eventually_ge_atTop (focusDivisor n)).and
    ((eventually_ge_atTop ((Room.focusedExponent m-21)/χ)).and ((eventually_ge_atTop (1/J₁)).and
    ((uni_warm_errors hρ W φ m B M K₂ θ Z hK n hZ g₁ (half_pos hδ)).and
    ((brief_dual_order hρ₁ W φ m B M K₂ θ Z n hZ b₀).and (uni_toll_costs hρ₁ W φ m B M K₂ θ Z n hK)))))))
  filter_upwards [hprice₀,hprice₁,hprice₂,eventually_ge_atTop (1/σ+1),hp,eventually_ge_atTop T,eventually_ge_atTop (10:ℝ),eventually_ge_atTop (1/J₀),
    eventually_ge_atTop ((1200:ℝ)^(2*n)),earlier_physical_probe_states W φ m B,
    brief_point_changes hσ W φ m B,uni_warm_errors hρ W φ m B M K₂ θ Z hK n hZ a hδ₀,
    uni_warm_mist hσ uσ hρ W φ m B M K₂ θ Z n,
    brief_cut_order hρ₁ W φ m B M K₂ θ Z n hZ hσ (uσ.trans (by norm_num)) g,
    reserve_even hρ₀ W φ m B hh,eventually_ge_atTop (800:ℝ),
    eventually_ge_atTop N₁]
    with N hprice₀ hprice₁ hprice₂ hσN hp hN hn hj hn' hstates hchanges hcost hmist hprev hres hN' hN₁'
  obtain ⟨hp₁,hdiv,hcost',hj₁,hcost₁,hprice₃,hprice₄⟩ := hN₁ N hN₁'
  intro A C x₀ s d hr hx hrun hs₀
  obtain ⟨hf,ht,hraw,htoll⟩ := hT A (hN.trans d.fit.low)
  obtain ⟨D,hD,hP,hF⟩ := hf d.room.self_of_nhds (neg_neg A) hx (earlier_board_cap hR hrun)
  obtain ⟨D',F,hD',hP',hW⟩ := hp d hr hx hrun
  obtain ⟨D'',F',hD'',hP'',hW'⟩ := hp₁ d hr hx hrun
  have ha := hn.trans d.fit.low
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  obtain ⟨hw₀,hg,hq⟩ := d.earlier_board_strength hx
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg.le]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres' : d.ThermalReserve (2*ρ) := hres d hw hv
  refine ⟨D,D',D'',hD,hP,hD',hP',hD'',hP'',?_⟩
  intro k hk y hl hu hcut
  let e := (d.shot_between hk hl hu).1
  refine ⟨e,?_⟩
  intro a₁ b₁ ha₁ hb₁ x X H
  have hX := d.trial_budget_floor hw₀ hr hg hq ha₁ hb₁
    (scale_floor ha).1.le (Nat.floor_le s.pos.le) x
  have hsl : Alarm.Thermal.Slender y := by
    have hu : y ≤ -8 := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans
      ((d.radius_upper hk).trans (by linarith only [hN',d.fit.low]))
    refine ⟨Real.exp_le_one_iff.mpr (hu.trans (by norm_num)),?_⟩
    have hh : 2*Real.pi ≤ Real.exp (-y) :=
      le_trans (by linarith only [hu,Real.pi_le_four]) (Real.add_one_le_exp _)
    rw [Real.exp_neg] at hh
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
  obtain ⟨E₀,hE₀,h₀'⟩ := hprev d hk hr hres' hl hu hcut X hX e hsl
  obtain ⟨E₁,hE₁,h₁⟩ := hcost d hk hr hres' (neg_neg A) hl hu hcut X hX e hsl
  obtain ⟨E₂,hE₂,h₂⟩ := hmist d hk hr hres' (neg_neg A) hl hu X hX e
  have hJ' := (div_le_iff₀' hJ₀).mp ((hj.trans d.fit.low).trans (scale_floor ha).2)
  obtain ⟨Y₀,hy₀,hv₀⟩ := hprice₀ d hk hres' X hX
  obtain ⟨Y₁,hy₁,hv₁⟩ := hprice₁ d hk hres' X hX
  obtain ⟨Y₂,hy₂,hv₂⟩ := hprice₂ d hk hr hres' hl hu hcut X hX e hsl
  obtain ⟨E₃,hE₃,h₃⟩ := hcost₁ d hk hr hres' (neg_neg A) hl hu hcut X hX e hsl
  obtain ⟨Y₃,hy₃,hv₃⟩ := hprice₃ d hk hr hres' hl hu hcut X hX e hsl
  obtain ⟨Y₄,hy₄,hv₄⟩ := hprice₄ d hk hres' X hX
  have hJ'' := (div_le_iff₀' hJ₁).mp ((hj₁.trans d.fit.low).trans (scale_floor ha).2)
  have hsingle := d.uni_far_common (a:=a) (g:=g) (n:=n) (Z:=Z) e hk X uσ ha (hσN.trans d.fit.low) (hn'.trans d.fit.low) hZ hr hl hu hcut hJ' hsl hδ₀
      (zero_le_one.trans hG) (zero_le_one.trans hL) hs₀ hF (hW hk hl hu e) (ht d.room.self_of_nhds)
      (hstates d hk hr hw hl hu e X) (hchanges d hk hr hw hl hu e X) h₀' h₁ h₂ hv₀ hv₁ hv₂
  have hbulk := brief_score_as_bulk (a:=a) a.hL a.hκ a.hγ (ht d.room.self_of_nhds)
  have hraw₀ := hraw d hr hx hk hl hu e hsl
  refine ⟨E₀,E₁,E₂,E₃,Y₀,Y₁,Y₂,Y₃,Y₄,hE₀.limit hρ₂,hE₁,hE₂,
    hy₀.limit hρ₂,hy₁.limit hρ₂,hy₂.limit hρ₂,
    hE₃,hy₃.limit hρ₂,hy₄.limit hρ₂,hv₄,hsingle,?_⟩
  constructor
  · exact pinned_twins (d:=d) (e:=e) (hk:=hk) (g:=g₁) (a:=a) (rule:=g) (b₀:=b₀)
        (G:=G₁) (L:=L₁) (χ:=χ) (B₀:=B₀) (n:=n) (D:=D₄) (K:=K) (K':=K') (F:=F')
      (D₀:=D₀) (D₁:=D₁) (C₀:=C₀) (C₁:=C₁) (C':=C') (X:=X)
      (E₀:=E₀) (E₁:=E₁) (E₂:=E₂) (E₃:=E₃) (Y₀:=Y₀) (Y₃:=Y₁) (Y₄:=Y₂) (Y₅:=Y₃) (Y₆:=Y₄) ha (hn'.trans d.fit.low) (hσN.trans d.fit.low) hr hl hu hZ hJ' hJ''
      hδ hδ₀ hγ hγ₁ hα (zero_le_one.trans hG₁) (zero_le_one.trans hL₁) hD₄.le
      rfl rfl (hdiv.trans d.fit.low) (hcost'.trans d.fit.low) htoll hs₀ hraw₀
      (hW' hk hl hu e) hbulk hsingle h₃ hv₃ hv₄
  exact rect_twins (d:=d) (e:=e) (hk:=hk) (g:=g₁) (a:=a) (rule:=g) (b₀:=b₀)
    (G:=G₁) (L:=L₁) (χ:=χ) (B₀:=B₀) (n:=n) (D:=D₄) (K:=K) (K':=K') (F:=F')
    (D₀:=D₀) (D₁:=D₁) (C₀:=C₀) (C₁:=C₁) (C':=C') (X:=X)
    (E₀:=E₀) (E₁:=E₁) (E₂:=E₂) (E₃:=E₃) (Y₀:=Y₀) (Y₃:=Y₁) (Y₄:=Y₂) (Y₅:=Y₃) (Y₆:=Y₄) ha (hn'.trans d.fit.low) (hσN.trans d.fit.low) hr hl hu hZ hJ' hJ''
    hδ hδ₀ hγ hγ₁ hα (zero_le_one.trans hG₁) (zero_le_one.trans hL₁) hD₄.le
    rfl rfl (hdiv.trans d.fit.low) (hcost'.trans d.fit.low) htoll hs₀ hraw₀
    (hW' hk hl hu e) hbulk hsingle h₃ hv₃ hv₄



end Board
end Gauge
end Critical.Shield.Method.Vary
end