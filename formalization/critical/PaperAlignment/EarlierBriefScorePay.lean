import PaperAlignment.EarlierBriefScoreKernel

/-! Signed pre-change rows of the actual score, including the Ritz and boundary errors. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefScorePayUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ J₀ C₀ δ₀ ξ F G : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {v : ℕ → Ω} {x : UnitTorus}
local notation "n₀" => (⌊A⌋₊:ℝ)

variable {d} {e}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem brief_score_as_bulk {h : s.Room w}
    (hL : 0 < a.L) (hk : 0 < a.κ) (hg : 0 < a.γ)
    (hh : h.BriefScoreBulk J₀ C₀ δ₀ a.L a.κ a.γ) :
    h.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ := by
  intro j hj t r z u l f
  obtain ⟨hc,hs⟩ := hh j hj z u l
  refine ⟨hc,?_⟩
  intro i hi y hy b hb hb' hv σ hσ W
  have ht := s.grid.pos (j+1)
  have h₁ := hs i hi y hy hb hb' hv
  have h₂ := earlier_focused_energy (b:=b) ht (Real.sqrt_pos.mpr ht)
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using s.grid.unit _ hj⟩) hk hg h₁
  refine ⟨fun T => h₂ T hσ,fun T => h₂ T hσ,?_⟩
  intro T T'
  have he : h.earlierFocusedOld hj (hi.trans hj.le) hy z f T -
      h.earlierFocusedOld hj (hi.trans hj.le) hy z f T' =
      h.earlierFocusedOld hj (hi.trans hj.le) hy z f (T-T') := by
    simp only [earlierFocusedOld,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  rw [he,mul_one]
  exact (h₂ (T-T') hσ).trans (le_add_of_nonneg_left
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (h₂ T hσ))))

theorem brief_score_reserve {hi : i ≤ endIndex} {X : TangentV} {Y : ℝ}
    (hδ : 0 ≤ δ₀) (h : d.BriefWarmReserve hi X y a δ₀ ξ v Y)
    (e : s.Shot y) (hj : j ∈ Finset.Ico (ind i) (s.grid.firstFace y)) :
    let T := d.current hi hi X v
    let b := d.site hi
    let t := s.grid.t (j+1)
    let σ := scaling w A (r₀) X
    let V := passing w A (r₀) X
    let D := d.state hi X v j
    pulseLoss t b.S (a.L*A^2) A a.γ*(b.S*‖T‖) ≤ Y ∧
    σ*(earlierFormFee s j V D*Real.exp (-ξ*A)) ≤ Y := by
  intro T b t σ V D
  have hb := b.positive
  have ha := s.pos
  have ht := s.grid.pos (j+1)
  have hh := (Finset.mem_Ico.mp hj).2
  have hc := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hc
  rw [RealAxis.HeatSymbol.time,neg_neg] at hc
  have hτ : t ≤ (Real.exp y)^2 := (s.grid.increasing hh e.bound).trans hc
  have hr := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hτ⟩
  constructor
  · have hL : pulseLoss t b.S (a.L*A^2) A a.γ ≤ pulseLoss ((Real.exp y)^2) b.S (a.L*A^2) A a.γ := by
      unfold pulseLoss
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le hτ _) (by positivity)) (by positivity))
        (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right hL (by positivity)).trans
      ((le_mul_of_one_le_left (by unfold pulseLoss;positivity) (Real.one_le_exp ha.le)).trans h.2.1)
  have hσ : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hu := (focusTail_parts (hh.trans_le e.bound) hδ hr (h.2.2 _ hj)).1
  exact (le_div_iff₀' hσ).mp (hu.trans (mul_le_of_le_one_left
    (div_nonneg h.1 hσ.le) (s.grid.unit _ (hh.trans_le e.bound))))

private theorem brief_score_error {I J : ℂ} {Y T c u v : ℝ}
    (hc : 0 < c) (hI : ‖I-J‖ ≤ Y)
    (hT : c*|T-u| ≤ Y) (hu : u = -I.re/c-v) :
    |c*T + J.re + c*v| ≤ 2*Y := by
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm (I-J)).trans hI)
  rw [Complex.sub_re] at h₁
  rw [←abs_of_pos hc,←abs_mul] at hT
  have h₂ := abs_le.mp hT
  rw [hu,mul_sub,mul_sub,mul_div_cancel₀ _ hc.ne'] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

def BriefScoreAt (d : Board s w N θ M) (hi : i ≤ endIndex) (hσ : 0 < σ)
    (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω) (hj : j < s.grid.k) (u : UnitTorus)
    (X : TangentV) (Y : ℝ) :=
  let τ := s.scheduled d.fit d.small hi
  let b := d.site hi
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  let D := (stripPulse a.hκ*a.L)^2 * A^(n*7+6)
  let E := pulseLoss t b.S (a.L*A^2) A a.γ
  let c := scaling w A (r₀) X
  let δX := passing w A (r₀) X
  ∀ l, let f := (m.probes r).p l u
    let g := d.room.self_of_nhds.selected hj v f
    let F := d.room.self_of_nhds.frozenVectorRate j v δX (d.state hi X v j) u l
    let S := (⟪g,d.earlierFrozenPrefix hi X v j g⟫_ℂ).re/t
    ∃ V : PT → ℂ, StripKernel (u,u) r a.κ (D/r^8) V ∧
      (∀ T : Op,
      ‖d.room.self_of_nhds.earlierFocusedOld hj τ.bound τ.arc v f T -
        ∫ z, V z * Reading.shortReport b.positive hσ T z ∂ν₂‖ ≤ E*(b.S*‖T‖)) ∧
      E*(b.S*‖d.current hi hi X v‖) ≤ Y ∧
      |c*F + (∫ z, V z * d.briefWarmEntry hσ hi X z v ∂ν₂).re + c*S| ≤ 2*Y

theorem brief_score_at {hi : i ≤ endIndex} {X : TangentV} {Y : ℝ}
    (hδ : 0 ≤ δ₀) (h : d.BriefWarmReserve hi X y a δ₀ ξ v Y)
    (e : s.Shot y) (hj : j ∈ Finset.Ico (ind i) (s.grid.firstFace y))
    (hprobe : d.EarlierProbeState (y:=y) i hi X v)
    (hg : d.RateGates e 0 v v 0 K F G L 1 ξ)
    {hj₁ : j < s.grid.k} {u : UnitTorus} (hu : d.BriefScoreKernel hi hσ a n v hj₁ u) :
    d.BriefScoreAt hi hσ a n v hj₁ u X Y := by
  intro l f g F₀ S
  obtain ⟨V,hV,hv⟩ := hu l
  obtain ⟨h₁,h₂⟩ := brief_score_reserve hδ h e hj
  have hp := (hg j (Finset.mem_Ico.mp hj).2 0 (by rw [dist_self];norm_num)).left
  refine ⟨V,hV,hv,h₁,?_⟩
  have hc := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have h₃ := hp.earlier_signed u l (passing w A (r₀) X) (d.state hi X v j)
  unfold briefWarmEntry
  simp_rw [d.strip_row]
  exact brief_score_error hc ((hv (d.current hi hi X v)).trans h₁)
    ((mul_le_mul_of_nonneg_left h₃ hc.le).trans h₂) (hprobe _ hj hj₁ f)

#print axioms brief_score_at


end Board
end Gauge
end Critical.Shield.Method.Vary
end