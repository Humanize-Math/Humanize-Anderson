import PaperAlignment.EarlierBriefRate
import PaperAlignment.EarlierBriefCharge
import PaperAlignment.EarlierBriefFull

/-! Simultaneous genuine integrals at the same chosen boundary for both good configurations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefJoinUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5400000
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
variable {θ C : ℝ} {i j k l n f p : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus



local notation "depth" => historyDepth θ (chosenPower Z) (2*n)



local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Tangent.Match
def BriefBare (d : Board s w N θ M) (e : s.Shot y) {δ : ℝ} (hδ : 0 < δ) (D : Set (ℕ → Ω)) (n : ℕ) (Y : (ℕ → Ω) → ℝ) :=
  (∀ z ∉ D, ∀ x, ∃ U : Finset ((l : ℕ) × Fin (s.grid.tiles l).n), U.card ≤ n ∧
    ∀ j < s.grid.firstFace y, ∀ u, dist u x ≤ A^3*Real.exp y →
      (⟨j,(s.grid.tiles j).label u⟩ : (l : ℕ) × Fin (s.grid.tiles l).n) ∉ U →
        d.room.self_of_nhds.mask j z u = 0 ∧ ∀ v, d.firstInsert v z j u = 0) ∧
  ∀ X : TangentV,
    let V := forward (r₀) w.2.1.2.1 X
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      let T := Shot.sandwich (d.point e) z V.2.1 (d.firstVariation y V z)
      (d.point e).S*‖d.pointRow e (Nat.zero_le (endIndex)) X z‖ ≤ Y z * shortSize s V ∧
      ∀ p : PT, ‖Reading.shortReport (d.point e).positive hδ T p‖ ≤
        shortProbeConstant δ * (Y z * shortSize s V) ∧
        ∀ (l : ℕ) (hl : l ≤ endIndex),
          Reading.shortReport (d.point e).positive hδ (d.pointRow e hl X z) p =
            Reading.shortReport (d.point e).positive hδ T p +
            ∑ j ∈ Finset.Ico 0 l, Reading.shortReport (d.point e).positive hδ (d.pointMotion e j X z) p

theorem brief_bare {D : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ} {d : Board s w N θ M}
    {e : s.Shot y} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hu : (d.point e).S ≤ 1)
    (h : d.BareObservation e D n Y) : d.BriefBare e hδ D n Y := by
  refine ⟨h.1,?_⟩
  intro X V
  filter_upwards [h.2 X,d.point_motion e X,
    (ae_restrict_iff' (d.room.self_of_nhds.safe_meas e.bound)).mp
      (d.room.self_of_nhds.tangentJet_eq d.room e.bound V)]
    with z h₁ h₂ h₃ hs T
  have he : d.pointRow e (Nat.zero_le (endIndex)) X z = T := by
    unfold T
    rw [d.point_eq,pointForce,d.U_first,Pi.zero_apply,sub_zero,h₃ hs,d.first_jet]
  refine ⟨(h₁ hs).1,?_⟩
  intro p
  refine ⟨?_,?_⟩
  · rw [←he]
    exact (strip_short_report hδ (d.point e).positive hu hδ' _ p).trans
      (mul_le_mul_of_nonneg_left (h₁ hs).1 (show 0 ≤ shortProbeConstant δ from sq_nonneg _))
  intro l hl
  rw [h₂ 0 l (Nat.zero_le _) hl,he]
  simp only [Reading.shortReport,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,inner_add_right,inner_sum,mul_add,Finset.mul_sum]
  

open Shot
local notation "UV" => UnitTorusL2
def BriefColumnsAt {d : Board s w N θ M} (e : s.Shot y) (hi : i ≤ endIndex)
    {δ : ℝ} {hδ : 0 < δ} (g : BriefFullRule q hδ) (u : UnitTorus) (z z' : ℕ → Ω) :=
  let b := d.site hi
  let a := d.point e
  let cost := g.L*A^3/b.S^2
  let r := Real.exp y
  let f := fun (v : ℕ → Ω) => returned a b v (shortNormal a hδ u)
  ShellBill (warm_pos b.positive) u r g.κ cost
    (cost*Real.exp (-(g.γ*A^2))) (f z) ∧
  ∀ x : UnitTorus, ∀ R : ℝ, 0 ≤ R → dist x u ≤ R/240 →
    (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      s.potentialAt (s.grid.firstFace y) w z (v:UV) =
        s.potentialAt (s.grid.firstFace y) w z' (v:UV)) →
    (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      s.potentialAt (ind i) w z (v:UV) = s.potentialAt (ind i) w z' (v:UV)) →
    ShellBill (warm_pos b.positive) u r g.κ (cost*Real.exp (-(g.α*(R/r))))
      (cost*Real.exp (-(g.γ*A^2))) (f z-f z')


def BriefCutPoint (D : Set (ℕ → Ω)) {δ : ℝ} {hδ : 0 < δ}
    (g : BriefFullRule q hδ) (hk : k < endIndex) (d : Board s w N θ M)
    (e : s.Shot y) (X : TangentV) (Z : ℝ) (n : ℕ) (Y : (ℕ → Ω) → ℝ) : Prop :=
    ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧ ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D →
    ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let r := Real.exp y
      Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), BriefColumnsAt (d:=d) e hi g u z z' ∧
        BriefColumnsAt (d:=d) e hi g u z' z) ∧
      ∀ v, v = z ∨ v = z' →
        (d.BriefCutAt hi e X g.single (largePower θ (chosenPower Z) (2*n)) p v (Y v)) ∧
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
        (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          d.shortRowEntry hδ hl X e.bound e.arc p v =
          d.shortPointOld e hδ hi X v p - Reading.shortJump (d.point e) hδ v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.shortReport (d.point e).positive hδ (d.pointMotion e j X v) p)

theorem brief_cut_point {D : Set (ℕ → Ω)} {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g₀ : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (Y : (ℕ → Ω) → ℝ) {δ : ℝ} {hδ : 0 < δ}
    (g : BriefFullRule q hδ) (hdA : 1/δ+1 ≤ A)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hg : d.good ⊆ d.room.self_of_nhds.safe (ind (endIndex)))
    {U : (ℕ → Ω) → ℝ} (ht : SimultaneousPoint D t U)
    (hf : d.BriefChangesAt e hδ hk X)
    (hY : ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        ∀ (p : PT), (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant z u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) →
        d.BriefCutAt hi e X g.single (largePower θ (chosenPower Z) (2*n)) p z (Y z)) :
    BriefCutPoint D g hk d e X Z n Y := by
  unfold BriefCutPoint
  unfold BriefChangesAt at hf
  obtain ⟨P₀,hp,h⟩ := ht
  refine ⟨_,hp.and (hY.and (hf.and (d.short_entry_restart e hδ X))),?_⟩
  intro z z' h₁ h₂ hz hz' hd hd' p
  have hs := Shot.later_safe d.room.self_of_nhds
    (((d.shot_between hk hl hu).2.2).trans (d.level_le le_rfl hk hr))
  obtain ⟨a,hal,hau,hc,hv⟩ := h z z' h₁.1 h₂.1 hz hz' hd hd' (hs (hg hz)) (hs (hg hz')) p
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans_lt hk
  obtain ⟨_,hl',hu'⟩ := d.shot_between hk hl hu
  have hi'' := (d.level_le hk.le hi hr).trans hl'
  have hb := d.brief_scale_separation hi'.le e hA hZ hδ hdA hau
  have hh v (hw : v = z ∨ v = z') u (hm : u ∈ ({p.1,p.2} : Set UnitTorus)) :=
    d.point_vacant hi'.le hu hu' ((hv v hw).2.2.1 u hm)
  have hc' (v v' : ℕ → Ω) (hV : v = z ∨ v = z') (hV' : v' = z ∨ v' = z') (u : UnitTorus) (h : u ∈ ({p.1,p.2} : Set UnitTorus)) :
      BriefColumnsAt (d:=d) e hi'.le g u v v' := by
    have H := g.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi'.le).arc e.arc (by linarith only [hA]) t.slender hb u v
      (hh v hV u h)
    exact ⟨H.1,fun x R hR hx => H.2 hR hx v' (hh v' hV' u h)⟩
  refine ⟨a,hal,hau,fun u hm => ⟨hc' z z' (.inl rfl) (.inr rfl) u hm,
    hc' z' z (.inr rfl) (.inl rfl) u hm⟩,?_⟩
  intro v hw
  refine ⟨?_,(hv v hw).2.1,(hv v hw).2.2.1,?_⟩
  · rcases hw with rfl|rfl
    · exact h₁.2.1 a p (hv _ (.inl rfl)).2.2.1
    exact h₂.2.1 a p (hv _ (.inr rfl)).2.2.1
  intro l hil hl''
  rcases hw with rfl|rfl
  · rw [h₁.2.2.2 _ l hil hl'' p,h₁.2.2.1 hz (hs (hg hz)) i hi p]
  rw [h₂.2.2.2 _ l hil hl'' p,h₂.2.2.1 hz' (hs (hg hz')) i hi p]

#print axioms brief_cut_point


end Board
end Gauge
end Critical.Shield.Method.Vary
end