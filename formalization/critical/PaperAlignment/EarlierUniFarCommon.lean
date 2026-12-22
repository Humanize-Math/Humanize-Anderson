import PaperAlignment.EarlierBriefScorePay
import PaperAlignment.EarlierUniSymmetric
import PaperAlignment.EarlierUniFarCertificate

/-! A common level for both samples, with one signed integral kernel for the complete earlier contribution. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniFarCommonUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {σ F G C₀ δ₀ J₀ Z : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "dep" => largePower θ (chosenPower Z) (2*n)

def UniView (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (k : ℕ) (X : TangentV)
    {σ : ℝ} {hσ : 0 < σ} (uσ : σ ≤ 1/100) (a : EarlierDrift) (n : ℕ) (p : PT)
    (v : ℕ → Ω) (δ₀ E₁ E₂ : ℝ) :=
  (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
    d.room.self_of_nhds.Vacant v u (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
  d.ChangeCells i hi X y n p.2 v ∧ d.EarlierProbeState (y:=y) i hi X v ∧
  d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁ ∧
  d.mildMist hσ uσ y hi X v ≤ E₂ ∧
  SignedKernel.Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v))

def UniFarCommon (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n : ℕ) (Z δ₀ P : ℝ) (D D' : Set (ℕ → Ω)) (E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ) :=
  ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧
  ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D → z ∉ D' → z' ∉ D' →
    ∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      ∀ v, v = z ∨ v = z' → d.UniFarAt hi e X uσ g a n f δ₀ P p v
        (E₀ v) (E₁ v) (E₂ v) (Y₀ v) (Y₁ v) (Y₂ v) ∧
          d.UniView hi e k X (hσ:=hσ) uσ a n p v δ₀ (E₁ v) (E₂ v)

variable {D D' : Set (ℕ → Ω)} {E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ}

private theorem uni_same_far_event {α : Type} [MeasurableSpace α] {μ : Measure α} {P : α → Prop} {x y z : α}
    (_h : ∀ᵐ w ∂μ, P w) (hu : x=y ∨ x=z)
    (hy : P y) (hz : P z) : P x := hu.elim (fun h => h.symm ▸ hy) (fun h => h.symm ▸ hz)

theorem uni_far_common (hk : k < endIndex) (X : TangentV) (uσ : σ ≤ 1/100)
    (hA : 10 ≤ A) (hσA : 1/σ+1 ≤ A) (hn : 1200^(2*n) ≤ A) (hZ : 30 ≤ Z) (hr : Regime C N θ)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1)) (hcut : (n₀)^(dep+2)*r₀ ≤ Real.exp y)
    (hJ : 1 ≤ J₀*(n₀)^2) (ht : Alarm.Thermal.Slender y)
    (hδ : 0 < δ₀) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hs : d.good ⊆ d.room.self_of_nhds.safe (ind (endIndex)))
    (hD : ∀ z ∉ D, Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      s.grid.k n (historyDepth θ (chosenPower Z) (2*n)))
    (hg : ∀ z ∉ D', d.RateGates e 0 z z 0 K F G L 1 (Room.focusedExponent m))
    (hb : d.room.self_of_nhds.BriefScoreBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (he : ∀ᵐ z ∂ν₀, z ∈ d.good → z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ (i : ℕ) (hi : i ≤ k), d.EarlierProbeState (y:=y) i (hi.trans hk.le) X z)
    (hf : d.BriefChangesAt e hσ hk X)
    (h₁ : ∀ᵐ z ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        ∀ p : PT, (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant z u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) →
        d.BriefCutAt hi e X g (dep) p z (E₀ z))
    (h₂ : ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) z (E₁ z))
    (h₃ : ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        d.mildMist hσ uσ y hi X z ≤ E₂ z)
    (hu₀ : ∀ᵐ z ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        briefLocalTail g.hκ ((stripPulse g.hκ*g.L)^2) A σ (dep*2*7+6) *
          ((d.site hi).S * ‖d.current hi hi X z‖) ≤ Y₀ z)
    (hu₁ : ∀ᵐ z ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        briefLocalTail a.hκ (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) A σ (dep*2*9+42) *
          ((d.site hi).S * ‖d.current hi hi X z‖) ≤ Y₁ z)
    (hu₂ : ∀ᵐ z ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        pulseLoss (d.point e).S (d.site hi).S (g.L*A^2) A g.γ*
          ((d.site hi).S*‖d.current hi hi X z‖) ≤ Y₂ z) :
    d.UniFarCommon hk e X uσ g a n Z δ₀ (focusGrowth q.setup.M G L C₀ n) D D' E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  have hc (z) (hz : z ∉ D) : Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      (ind (k+1)) n (historyDepth θ (chosenPower Z) (2*n)) :=
    fun j hj hj' => hD z hz j (hj.trans (d.restart_level_open hk).le) hj'
  have hx := (d.shot_between hk hl hu).2.2
  have hs₀ := Shot.later_safe d.room.self_of_nhds (hx.trans (d.level_le le_rfl hk hr))
  unfold BriefChangesAt at hf
  have hsym := ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => d.uni_report_hermitian (i:=i) hi X hσ
  have hall := hsym.and (hu₀.and (hu₁.and (hu₂.and (he.and (hf.and (h₁.and (h₂.and (h₃.and (d.short_entry_restart e hσ X)))))))))
  refine ⟨_,hall,?_⟩
  intro z z' hz hz' hgood hgood' hd hd' hw hw' p
  obtain ⟨j,hal,hau,_,_,hv⟩ := d.earlier_common_wide hr hk hA hl hu hcut p (hc _ hd) (hc _ hd')
  let i := candidate θ (chosenPower Z) k j
  have hi : i ≤ k := candidate_le _
  have hb₀ := d.point_ratios (hi.trans hk.le) e hA hZ hal hau
  rw [d.point_time] at hb₀
  have hb₁ : (d.site (hi.trans hk.le)).S ≤ (Real.exp y)^2 := by
    linarith only [hb₀.1,(d.site (hi.trans hk.le)).positive]
  refine ⟨j,hal,hau,?_⟩
  intro v hor
  have h₀' := uni_same_far_event hall hor hz hz'
  have hv₀ : v ∈ d.good := hor.elim (fun h => h.symm ▸ hgood) (fun h => h.symm ▸ hgood')
  have hv₁ : v ∉ D := hor.elim (fun h => h.symm ▸ hd) (fun h => h.symm ▸ hd')
  have hv₂ : v ∉ D' := hor.elim (fun h => h.symm ▸ hw) (fun h => h.symm ▸ hw')
  have hsafe := hs₀ (hs hv₀)
  obtain ⟨hher,hval₀,hval₁,hval₂,hprobe,hchange,hprev,hreserve,hmist,hrow⟩ := h₀'
  have hP : 0 ≤ focusGrowth q.setup.M G L C₀ n := by
    have := q.setup.nonneg
    unfold focusGrowth focusMultiplier focusFactor
    positivity
  have ha := brief_score_as_bulk (a:=a) a.hL a.hκ a.hγ hb
  have hold := brief_signed_old (e:=e) (d:=d) (g:=g) (hi:=hi.trans hk.le) hA hZ uσ hσA hi hk hr hl hu ht hal hau (hv _ hor)
  have hc' := d.point_cells hr hk hl hu (hc _ hv₁) j X
  have hh := uni_far_certificate (a:=a) (g:=g) (p:=p) (d:=d) (e:=e) (f:=dep) (hi:=hi.trans hk.le) uσ hA hn hu hJ hx ht hb₁ hδ hG hL (hg _ hv₂) ha
    (hv _ hor p.2 (by simp)) hold (uni_tiles (e:=e) (d:=d) (hi:=hi.trans hk.le) (X:=X) (hc' p.2))
  refine ⟨?_,hv _ hor,hc' p.2,hprobe hv₀ hsafe i hi,hreserve hsafe j,hmist hsafe j,hher i (hi.trans_lt hk) hv₀⟩
  refine uni_far_at hh hA hP hb₀.2 (brief_local_at hA hZ hP hal hau ?_ (hval₀ j) (hval₁ j))
    (hprobe hv₀ hsafe i hi) (hreserve hsafe j) (hmist hsafe j)
    (hher i (hi.trans_lt hk) hv₀) (hval₀ j) (hval₁ j) (hval₂ j)
  refine brief_warm_at uσ hA hn hu hJ hx ht hb₁ hb₀.2 hδ hG hL (hg _ hv₂) ha
    (hv _ hor p.2 (by simp)) (hprobe hv₀ hsafe i hi) hc'
    (hreserve hsafe j) (hprev j p (fun u hm => jump_vacancy (d:=d) hk hA (hv _ hor u hm))) (hmist hsafe j) ?_
  intro l hil hl'
  rw [hrow i l hil hl' p,hchange hv₀ hsafe i hi p]
  rfl


end Board
end Gauge
end Critical.Shield.Method.Vary
end