import PaperAlignment.EarlierBriefScoreBulk

/-! Physical signed kernels for the old part of every active pre-change test, uniformly for all boundary operators. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefScoreKernelUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ J₀ C₀ δ₀ : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {v : ℕ → Ω} {x : UnitTorus}
local notation "n₀" => (⌊A⌋₊:ℝ)

def BriefScoreKernel (d : Board s w N θ M) (hi : i ≤ endIndex) (hσ : 0 < σ)
    (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω) (hj : j < s.grid.k) (u : UnitTorus) :=
  let τ := s.scheduled d.fit d.small hi
  let b := d.site hi
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  let D := (stripPulse a.hκ*a.L)^2 * A^(n*7+6)
  let E := pulseLoss t b.S (a.L*A^2) A a.γ
  ∀ l, let f := (m.probes r).p l u
    ∃ V : PT → ℂ, StripKernel (u,u) r a.κ (D/r^8) V ∧
      ∀ T : Op,
      ‖d.room.self_of_nhds.earlierFocusedOld hj τ.bound τ.arc v f T -
        ∫ z, V z * Reading.shortReport b.positive hσ T z ∂ν₂‖ ≤ E*(b.S*‖T‖)

variable {d} {e}

include e in
theorem brief_score_kernel {hi : i ≤ endIndex} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (hA : 10 ≤ A) (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1)) (ht : Real.exp y ≤ 1)
    (hN : (Real.exp y)^2/(d.site hi).S ≤ A^n)
    (hv : d.room.self_of_nhds.Vacant v x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (h : d.room.self_of_nhds.BriefScoreBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (hj : j ∈ Finset.Ico (ind i) (s.grid.firstFace y)) (hlit : d.EarlierLit x y v v j)
    (hj₁ : j < s.grid.k) {u : UnitTorus} (ha : dist u x ≤ A^3*Real.exp y) :
    d.BriefScoreKernel hi hσ a n v hj₁ u := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hj
  have hj₀ : j ∈ Finset.Ico (ind i) (ind (k+1)) := Finset.mem_Ico.mpr ⟨hl,hh.trans_le hk⟩
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  let b := d.site hi
  have hb := b.positive
  have hs : b.S ≤ t ∧ b.S ≤ J₀*t := by
    obtain ⟨a₀,ha₀,h₃⟩ := hlit
    exact d.earlier_focus_band hi hj₀ hA hu hJ hv ha₀ (h₃.elim id id)
  have hc := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hc
  rw [RealAxis.HeatSymbol.time,neg_neg] at hc
  have hτ : t ≤ (Real.exp y)^2 := (s.grid.increasing hh e.bound).trans hc
  have hr : r ≤ Real.exp y := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hτ⟩
  have ht₀ : 0 < t := s.grid.pos (j+1)
  have hr₀ := Real.sqrt_pos.mpr ht₀
  have ht₁ : t = r^2 := (Real.sq_sqrt ht₀.le).symm
  have hnb := (div_le_div_of_nonneg_right hτ hb.le).trans hN
  have hL := a.hL
  have hg := a.hγ
  have hA₀ := s.pos
  have he : Real.exp (-(a.γ*A^2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let τ := s.scheduled d.fit d.small hi
  intro l f
  have h₄ := (h j hj₁ v u l).2 (ind i) hl _ τ.arc hs.1 hs.2
    (d.earlier_focus_vacant hi (hh.trans_le hk) hA hu hr hv ha)
  obtain ⟨K,hK,hh⟩ := ShellBill.strip_pair (p:=(u,u)) hb (hs.1.trans_eq ht₁)
    hr₀ (hr.trans ht) a.hκ hσ (uσ.trans (by norm_num))
    (by positivity : 0 < a.L*A^3/b.S^2) he h₄ h₄
  obtain ⟨V,hV,hv⟩ := strip_normalize hb (show 0 ≤ t^3*b.base^2 by positivity) hσ hK hh
  refine ⟨V,hV.raise (strip_scaled hA₀.le hr₀ ht₁ hb (Shot.Tariff.right b) hnb),?_⟩
  intro T
  exact (hv T).trans (coeff_loss ht₀ hb (Shot.Tariff.right b) (norm_nonneg _))

#print axioms brief_score_kernel


end Board
end Gauge
end Critical.Shield.Method.Vary
end