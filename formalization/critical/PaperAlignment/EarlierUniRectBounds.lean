import PaperAlignment.EarlierUniRectangles
import PaperAlignment.EarlierUniPinnedPairs

/-! Recenter a countable family of local sensor and probe estimates without losing the exponential gain. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectBoundsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
local notation "samples" => (SProd.sprod (ae ν₀) (ae ν₀))
local notation "obs" => s.grid.firstFace y
variable {σ D₀ J₁ K' C₁ C' D δ γ γ₀ U G α F : ℝ} {hσ : 0 < σ}
variable {d} {e} {b₀ g : EarlierDrift} {E : Set (ℕ → Ω)}

theorem rect_window (hα : 0 < α) (hL : 0 ≤ L)
    (hw : d.PinnedWindow e E D G L α K F) :
    ∀ᶠ p in samples, ∀ (x : UnitTorus) (U : ℝ), 0 < U → D*Real.exp y ≤ U →
      rawRead W (testing (2*U) x) p.1 = rawRead W (testing (2*U) x) p.2 →
    p.1 ∉ E → p.2 ∉ E →
    p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ j, ∀ hj : j < s.grid.firstFace y, ∀ u : UnitTorus, dist u x ≤ U/2 →
      let ξ := Room.focusedExponent m
      d.room.self_of_nhds.SensorPair (hj.trans_le e.bound) p.1 p.2 u K A F
        (Real.exp (-ξ*A)) G L (earlierRateScale α ξ A (U/4/Real.exp y)) := by
  let Q : UnitTorus → ℝ → ((ℕ → Ω) × (ℕ → Ω)) → Prop := fun x U p =>
    p.1 ∉ E → p.2 ∉ E →
    p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ j, ∀ hj : j < s.grid.firstFace y, ∀ u : UnitTorus, dist u x ≤ U/2 →
      let ξ := Room.focusedExponent m
      d.room.self_of_nhds.SensorPair (hj.trans_le e.bound) p.1 p.2 u K A F
        (Real.exp (-ξ*A)) G L (earlierRateScale α ξ A (U/4/Real.exp y))
  filter_upwards [rect_fiber W (Q:=Q) (D:=D*Real.exp y) (fun x _ hU => hw x hU)]
    with p hp x U hU hD he h₁ h₂ h₃ h₄ j hj u hu ξ
  obtain ⟨a,V,hV,h⟩ := hp x U hU hD he
  have hd : 0 ≤ dist x a := dist_nonneg
  have hUV : U ≤ V := by linarith only [hV,hd]
  have hs := h h₁ h₂ h₃ h₄ j hj u (by linarith only [dist_triangle u x a,hV,hu,hd])
  have hc : 1 ≤ earlierRateScale α ξ A (U/4/Real.exp y) := by
    have hξ : 22 ≤ ξ := by unfold ξ Room.focusedExponent; linarith only [historyExponent_nonneg m]
    exact Real.one_le_exp_iff.mpr (le_min (by positivity)
      (mul_nonneg (by linarith only [hξ]) s.pos.le))
  have hk : earlierRateScale α ξ A (U/4/Real.exp y) ≤ earlierRateScale α ξ A (V/4/Real.exp y) := by
    unfold earlierRateScale
    gcongr
  have ht := one_div_le_one_div_of_le (zero_lt_one.trans_le hc) hk
  exact ⟨hs.probes,hs.cutoff,hs.threshold,hs.left,hs.right,hc,hs.input,
    hs.drive.trans (mul_le_mul_of_nonneg_left ht hL),fun y hy => (hs.vector y hy).trans ht⟩

theorem rect_raw (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hD : 0 ≤ D)
    (hraw : d.PinnedRaw e hσ b₀ g D₀ J₁ K' C₁ C' D δ γ γ₀) :
    ∀ᶠ z in samples, ∀ (x : UnitTorus) (U : ℝ), 0 < U → D₀*Real.exp y ≤ U →
      rawRead W (testing (2*U) x) z.1 = rawRead W (testing (2*U) x) z.2 →
      d.room.self_of_nhds.EarlierFocusedWindow (obs) x z.1 z.2 U K' C₁ δ
        (C'*Real.exp (-(γ*(U/Real.exp y)))) ∧
      d.room.self_of_nhds.EarlierReturnGates (obs) x z.1 z.2 U J₁ g.L g.κ g.γ
        (Real.exp (-(g.α*(U/2/Real.exp y)))) ∧
      b₀.briefTest hσ d.room.self_of_nhds e.bound e.arc (U/2) x z.1 z.2 ∧
      (z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
        d.MildNearInputs e hσ 0 x (U/2) (D*Real.exp (-(γ₀*(U/2/Real.exp y)))) z.1 z.2) := by
  let Q : UnitTorus → ℝ → ((ℕ → Ω) × (ℕ → Ω)) → Prop := fun x U z =>
      d.room.self_of_nhds.EarlierFocusedWindow (obs) x z.1 z.2 U K' C₁ δ
        (C'*Real.exp (-(γ*(U/Real.exp y)))) ∧
      d.room.self_of_nhds.EarlierReturnGates (obs) x z.1 z.2 U J₁ g.L g.κ g.γ
        (Real.exp (-(g.α*(U/2/Real.exp y)))) ∧
      b₀.briefTest hσ d.room.self_of_nhds e.bound e.arc (U/2) x z.1 z.2 ∧
      (z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
        d.MildNearInputs e hσ 0 x (U/2) (D*Real.exp (-(γ₀*(U/2/Real.exp y)))) z.1 z.2)
  filter_upwards [rect_fiber W (Q:=Q) (D:=D₀*Real.exp y) (fun x _ hU => hraw x hU)]
    with z hz x U hu h₀' he
  obtain ⟨a,V,hV,hp,hh,hq,hw⟩ := hz x U hu h₀' he
  have hd : 0 ≤ dist x a := dist_nonneg
  have hUV : U ≤ V := by linarith only [hV,hd]
  have hc (b : UnitTorus) (hb : dist x b ≤ U/480) : dist a b ≤ V/480 :=
    by linarith only [dist_triangle a x b,dist_comm a x,hV,hb]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj hj' b hb t r l f
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp j hj hj' b (by linarith only [dist_triangle b x a,hV,hb,hd]) l
    refine ⟨h₁,h₂,h₃,h₄.trans ?_⟩
    rw [← mul_assoc,← mul_assoc]
    have hn := (norm_nonneg _).trans h₄
    rw [← mul_assoc] at hn
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hUV (Real.exp_pos _).le) hγ.le)))
        (nonneg_of_mul_nonneg_left hn (Real.exp_pos _))
  · intro j hj hj' i hi u h₁ b t r h₂ h₃ v hv h₄ h₅ l σ' hσ' V₀
    obtain ⟨ha,hb,hc'⟩ := hh j hj hj' i hi u h₁ h₂ h₃ v (hc _ hv) h₄ h₅ l hσ'
    refine ⟨ha,hb,fun T T' => (hc' T T').trans ?_⟩
    have hβ : Real.exp (-(g.α*(V/2/Real.exp y))) ≤ Real.exp (-(g.α*(U/2/Real.exp y))) := by
      have := g.hα
      gcongr
    have ht : 0 ≤ t := (s.grid.pos _).le
    have hprice : 0 ≤ pulsePrice t b.S (g.L*A^2) A g.κ := by
      unfold pulsePrice
      have := b.positive
      positivity
    have hw : 0 ≤ V₀ T := Real.sqrt_nonneg _
    gcongr
  · intro i hi u h₁ b b' h₂ v hv h₃ h₄
    have hv' : dist a v ≤ V/2/240 := by
      have ht := hc v (by linarith only [hv])
      linarith only [ht]
    obtain ⟨ha,hb,hc'⟩ := hq hi h₁ h₂ v hv' h₃ h₄
    refine ⟨ha,hb,hc'.enlarge ?_ le_rfl⟩
    have := b₀.hL
    have := b₀.hα
    have := s.pos
    gcongr
  intro h₁ h₂
  obtain ⟨ha,_,_,hb,hc',he'⟩ := hw h₁ h₂
  have ht : testing (U/2/5) x ⊆ testing (V/2/5) a := by
    intro b hb
    change dist b x ≤ _ at hb
    change dist b a ≤ _
    linarith only [dist_triangle b x a,hV,hb,hd]
  have hs (f : UnitTorusDomain) (hf : Screen.Supported f (testing (U/2/5) x)) :
      Screen.Supported f (testing (V/2/5) a) :=
    hf.mono fun _ hy hu => hy (fun hx => hu (ht hx))
  have hcost : D*Real.exp (-(γ₀*(V/2/Real.exp y)))/(d.point e).S ≤
      D*Real.exp (-(γ₀*(U/2/Real.exp y)))/(d.point e).S := by
    have := (d.point e).positive
    gcongr
  refine ⟨ha,by positivity,by positivity,fun f hf => (hb f (hs f hf)).trans
    (mul_le_mul_of_nonneg_right hcost (norm_nonneg _)),?_,fun f hf => he' f (hs f hf)⟩
  intro v hv
  have ht := hc v (by linarith only [hv])
  exact (hc' v (by linarith only [ht])).trans hcost


end Board
end Gauge
end Critical.Shield.Method.Vary
end